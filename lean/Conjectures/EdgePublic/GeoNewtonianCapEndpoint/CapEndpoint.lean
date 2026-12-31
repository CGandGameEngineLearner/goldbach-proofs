import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoundaryInversion
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoundaryInversionSmooth
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CapEndpoint

/-! ### Section 1: Eq. (21) Potential Average Interface and C^4 Calculus Helpers -/

def PotentialAvgHyp (d : ℕ) : Prop :=
  ∃ (c0 C21 : ℝ) (N0 : ℕ), 0 < c0 ∧ c0 ≤ 1 / 16 ∧ 0 < C21 ∧ 2 ≤ N0 ∧
    ∀ {N : ℕ}, N0 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (z0 : Sphere d) {r B : ℝ}, hScale d N ≤ r → r ≤ c0 → 0 ≤ B →
        ∀ {ψ : E d → ℝ}, ContDiff ℝ 2 ψ →
          (∀ ζ : Sphere d, r < ‖ζ.1 - z0.1‖ → ψ ζ.1 = 0) →
          (∀ k ≤ 2, ∀ u : E d, ‖iteratedFDeriv ℝ k ψ u‖ ≤ B * r ^ (-(k : ℤ))) →
          |∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * ψ y.1 ∂(σ d)| ≤
            C21 * B * (N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d * (r / hScale d N) ^ (-(1 : ℝ) / 80)

private lemma zpow_neg_scale_le {s1 s2 c : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hc : 1 ≤ c) (hle : s2 ≤ c * s1) {k m : ℕ} (hk : k ≤ m) :
    s1 ^ (-(k : ℤ)) ≤ c ^ m * s2 ^ (-(k : ℤ)) := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have h1 : (s1 ^ k)⁻¹ ≤ c ^ k * (s2 ^ k)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (pow_pos hs1 k) (pow_pos hs2 k), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hs2.le hle k
  exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hk) (by positivity))

private lemma geom_sum_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne]
  have hrew : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
    have hne1 : q - 1 ≠ 0 := by linarith
    have hne2 : 1 - q ≠ 0 := by linarith
    field_simp [hne1, hne2]; ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 n]) (by linarith)

private lemma rpow_scale_reduce {d : ℕ} (hd : 2 ≤ d) {h a r : ℝ} (hh : 0 < h) (ha : 0 < a) (har : a ≤ r) :
    (a / h) ^ (d - 1) * (r / h) ^ (-(1 : ℝ) / 80) ≤ (a / h) ^ (((d : ℝ) - 1) - 1 / 80) := by
  have hrp : (r / h) ^ (-(1 : ℝ) / 80) ≤ (a / h) ^ (-(1 : ℝ) / 80) :=
    Real.rpow_le_rpow_of_nonpos (div_pos ha hh) (div_le_div_of_nonneg_right har hh.le) (by norm_num)
  refine (mul_le_mul_of_nonneg_left hrp (pow_nonneg (div_nonneg ha.le hh.le) _)).trans_eq ?_
  rw [← Real.rpow_natCast (a / h) (d - 1), ← Real.rpow_add (div_pos ha hh),
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; congr 1; ring

private lemma smoothTransition_deriv_bound4 :
    ∃ M_θ : ℝ, 1 ≤ M_θ ∧ ∀ k ≤ 4, ∀ t : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ M_θ := by
  have hexM : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ M := by
    intro k
    have hcont : Continuous (iteratedFDeriv ℝ k Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := (k : ℕ))).continuous_iteratedFDeriv le_rfl
    obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M0 1, by positivity, fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 2
    · exact (hM0 t ht).trans (le_max_left _ _)
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)]
        exact (Real.smoothTransition.le_one t).trans (le_max_right _ _)
      | succ k' =>
        rcases ht with hlt | hgt
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] 0 := by
            filter_upwards [gt_mem_nhds hlt] with s hs
            exact Real.smoothTransition.zero_of_nonpos (by linarith)
          rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev (k' + 1), norm_zero]; positivity
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
            filter_upwards [lt_mem_nhds hgt] with s hs
            exact Real.smoothTransition.one_of_one_le (by linarith)
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev (k' + 1)).eq_of_nhds,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero]; positivity
  choose Mk _ hMk using hexM
  let M_θ : ℝ := max 1 (max (Mk 0) (max (Mk 1) (max (Mk 2) (max (Mk 3) (Mk 4)))))
  refine ⟨M_θ, le_max_left _ _, fun k hk t => (hMk k t).trans ?_⟩
  interval_cases k <;> simp [M_θ]

private lemma norm_iteratedFDeriv_mul_scale_le_m
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {m : ℕ} {f g : E' → ℝ} (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g)
    {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s)
    (hf_bd : ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ A * s ^ (-(k : ℤ)))
    (hg_bd : ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ B * s ^ (-(k : ℤ)))
    {k : ℕ} (hk : k ≤ m) (x : E') :
    ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤ (2 : ℝ) ^ m * A * B * s ^ (-(k : ℤ)) := by
  have hkm : ((k : ℕ∞) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    change ((k : ℕ) : WithTop ℕ∞) ≤ ((m : ℕ) : WithTop ℕ∞); exact_mod_cast hk
  refine (norm_iteratedFDeriv_mul_le hf hg x (n := k) hkm).trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
        (k.choose i : ℝ) * (A * B * s ^ (-(k : ℤ))) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : s ^ (-(i : ℤ)) * s ^ (-((k - i : ℕ) : ℤ)) = s ^ (-(k : ℤ)) := by
      rw [← zpow_add₀ hs.ne']; congr 1; omega
    have hmul : ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ ≤ A * B * s ^ (-(k : ℤ)) := by
      calc ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
          ≤ (A * s ^ (-(i : ℤ))) * (B * s ^ (-((k - i : ℕ) : ℤ))) :=
            mul_le_mul (hf_bd i (by omega) x) (hg_bd (k - i) (by omega) x)
              (norm_nonneg _) (mul_nonneg hA (zpow_nonneg hs.le _))
        _ = A * B * (s ^ (-(i : ℤ)) * s ^ (-((k - i : ℕ) : ℤ))) := by ring
        _ = A * B * s ^ (-(k : ℤ)) := by rw [hpow]
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 ^ k : ℝ) from by
    exact_mod_cast Nat.sum_range_choose k]
  calc (2 ^ k : ℝ) * (A * B * s ^ (-(k : ℤ)))
      ≤ (2 : ℝ) ^ m * (A * B * s ^ (-(k : ℤ))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
          (mul_nonneg (mul_nonneg hA hB) (zpow_nonneg hs.le _))
    _ = (2 : ℝ) ^ m * A * B * s ^ (-(k : ℤ)) := by ring

private lemma contDiff_mul_indicator {d : ℕ} {s t : Set (E d)}
    (hs : IsOpen s) (ht : IsOpen t) (hcov : s ∪ t = Set.univ)
    {η g : E d → ℝ} (hη : ContDiff ℝ 2 η) (hg : ContDiffOn ℝ 2 g s)
    (hη_zero : ∀ u ∈ t, η u = 0)
    {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r)
    (hη_bd : ∀ k ≤ 2, ∀ u ∈ s, ‖iteratedFDeriv ℝ k η u‖ ≤ A * r ^ (-(k : ℤ)))
    (hg_bd : ∀ k ≤ 2, ∀ u ∈ s, ‖iteratedFDeriv ℝ k g u‖ ≤ B * r ^ (-(k : ℤ))) :
    let ψ : E d → ℝ := s.indicator (fun u => η u * g u)
    ContDiff ℝ 2 ψ ∧
    (∀ u ∈ s, ψ u = η u * g u) ∧
    (∀ u ∈ t, ψ u = 0) ∧
    (∀ k ≤ 2, ∀ u : E d, ‖iteratedFDeriv ℝ k ψ u‖ ≤ 4 * A * B * r ^ (-(k : ℤ))) := by
  intro ψ
  have hψ_s : ∀ u ∈ s, ψ u = η u * g u := fun u hu => Set.indicator_of_mem hu _
  have hψ_t : ∀ u ∈ t, ψ u = 0 := fun u hu => by
    dsimp only [ψ]
    by_cases hus : u ∈ s
    · rw [Set.indicator_of_mem hus, hη_zero u hu, zero_mul]
    · exact Set.indicator_of_notMem hus _
  have hψ_cd : ContDiff ℝ 2 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro u
    have hu_mem : u ∈ s ∪ t := by rw [hcov]; exact mem_univ u
    rcases hu_mem with hus | hut
    · have hev : ψ =ᶠ[𝓝 u] fun y => η y * g y := by
        filter_upwards [hs.mem_nhds hus] with y hy; exact hψ_s y hy
      exact (hη.contDiffAt.mul (hg.contDiffAt (hs.mem_nhds hus))).congr_of_eventuallyEq hev
    · have hev : ψ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [ht.mem_nhds hut] with y hy; exact hψ_t y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨hψ_cd, hψ_s, hψ_t, fun k hk u => ?_⟩
  have hu_mem : u ∈ s ∪ t := by rw [hcov]; exact mem_univ u
  rcases hu_mem with hus | hut
  · have hev : ψ =ᶠ[𝓝 u] fun y => η y * g y := by
      filter_upwards [hs.mem_nhds hus] with y hy; exact hψ_s y hy
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds,
      ← iteratedFDerivWithin_of_isOpen k hs hus]
    have hk2 : ((k : ℕ∞) : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) := by
      change ((k : ℕ) : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞); exact_mod_cast hk
    refine (norm_iteratedFDerivWithin_mul_le hη.contDiffOn hg hs.uniqueDiffOn hus hk2).trans ?_
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i η s u‖ *
          ‖iteratedFDerivWithin ℝ (k - i) g s u‖ ≤
          (k.choose i : ℝ) * (A * B * r ^ (-(k : ℤ))) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_of_isOpen i hs hus, iteratedFDerivWithin_of_isOpen (k - i) hs hus]
      have hpow : r ^ (-(i : ℤ)) * r ^ (-((k - i : ℕ) : ℤ)) = r ^ (-(k : ℤ)) := by
        rw [← zpow_add₀ hr.ne']; congr 1; omega
      have hp : ‖iteratedFDeriv ℝ i η u‖ * ‖iteratedFDeriv ℝ (k - i) g u‖ ≤ A * B * r ^ (-(k : ℤ)) := by
        calc ‖iteratedFDeriv ℝ i η u‖ * ‖iteratedFDeriv ℝ (k - i) g u‖
            ≤ (A * r ^ (-(i : ℤ))) * (B * r ^ (-((k - i : ℕ) : ℤ))) :=
              mul_le_mul (hη_bd i (by omega) u hus) (hg_bd (k - i) (by omega) u hus)
                (norm_nonneg _) (mul_nonneg hA (zpow_nonneg hr.le _))
          _ = A * B * (r ^ (-(i : ℤ)) * r ^ (-((k - i : ℕ) : ℤ))) := by ring
          _ = A * B * r ^ (-(k : ℤ)) := by rw [hpow]
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 ^ k : ℝ) from by
      exact_mod_cast Nat.sum_range_choose k]
    have h2k : (2 ^ k : ℝ) ≤ 4 := by
      have : (2 ^ k : ℝ) ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hk
      linarith
    calc (2 ^ k : ℝ) * (A * B * r ^ (-(k : ℤ)))
        ≤ 4 * (A * B * r ^ (-(k : ℤ))) :=
          mul_le_mul_of_nonneg_right h2k (mul_nonneg (mul_nonneg hA hB) (zpow_nonneg hr.le _))
      _ = 4 * A * B * r ^ (-(k : ℤ)) := by ring
  · have hev : ψ =ᶠ[𝓝 u] 0 := by
      filter_upwards [ht.mem_nhds hut] with y hy; exact hψ_t y hy
    rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev k, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hB) (zpow_nonneg hr.le _)

/-- Smooth radial cutoff equal to `1` on `‖u - z0‖ ≤ R1` and `0` on `‖u - z0‖ ≥ R2`. -/
def radialCut {d : ℕ} (z0 : E d) (R1 R2 : ℝ) (u : E d) : ℝ :=
  1 - Real.smoothTransition ((‖u - z0‖ ^ 2 - R1 ^ 2) / (R2 ^ 2 - R1 ^ 2))

private lemma quad_iteratedFDeriv_bounds {d : ℕ} (z0 : E d) (R1 R2 : ℝ)
    (hR1 : 0 < R1) (hR12 : R1 < R2) {u : E d} (hu : ‖u - z0‖ ≤ R2) {i : ℕ} (hi1 : 1 ≤ i) :
    let f : E d → ℝ := fun x => (inner ℝ (x - z0) (x - z0) - R1 ^ 2) / (R2 ^ 2 - R1 ^ 2)
    ‖iteratedFDeriv ℝ i f u‖ ≤ (2 * (R2 - R1)⁻¹) ^ i := by
  intro f
  let D : ℝ := R2 ^ 2 - R1 ^ 2
  have ha_pos : 0 < R2 - R1 := by linarith
  have hsum_pos : 0 < R2 + R1 := by linarith
  have hD_fac : D = (R2 - R1) * (R2 + R1) := by dsimp [D]; ring
  have hD_pos : 0 < D := by rw [hD_fac]; exact mul_pos ha_pos hsum_pos
  have hf_fd : fderiv ℝ f = fun x => (2 / D) • innerSL ℝ (x - z0) := by
    funext x
    have hsub : HasFDerivAt (fun y : E d => y - z0) (ContinuousLinearMap.id ℝ (E d)) x :=
      (hasFDerivAt_id x).sub_const z0
    have hq : HasFDerivAt (fun y : E d => inner ℝ (y - z0) (y - z0)) ((2 : ℝ) • innerSL ℝ (x - z0)) x := by
      have h1 := hsub.inner ℝ hsub
      convert h1 using 1
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
      rw [real_inner_comm v (x - z0)]; ring
    have h2 : HasFDerivAt (fun y : E d => D⁻¹ * (inner ℝ (y - z0) (y - z0) - R1 ^ 2))
        (D⁻¹ • ((2 : ℝ) • innerSL ℝ (x - z0))) x :=
      (hq.sub_const (R1 ^ 2)).const_smul D⁻¹
    have hfun : f = fun y : E d => D⁻¹ * (inner ℝ (y - z0) (y - z0) - R1 ^ 2) := by
      funext y; dsimp [f, D]; rw [div_eq_inv_mul]
    rw [hfun, h2.fderiv, smul_smul, div_eq_mul_inv, mul_comm]
  have hf_fd2 : fderiv ℝ (fderiv ℝ f) = fun _ => (2 / D) • (innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ) := by
    funext x; rw [hf_fd]
    let L : E d →L[ℝ] E d →L[ℝ] ℝ := (2 / D) • (innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ)
    have h1 : HasFDerivAt (fun y : E d => L (y - z0)) (L.comp (ContinuousLinearMap.id ℝ (E d))) x :=
      (L.hasFDerivAt (x := x - z0)).comp x ((hasFDerivAt_id x).sub_const z0)
    rw [ContinuousLinearMap.comp_id] at h1; exact h1.fderiv
  have hinner_op : ‖(innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w => by
        simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm v w
  have hi_cases : i = 1 ∨ i = 2 ∨ 3 ≤ i := by omega
  rcases hi_cases with rfl | rfl | hi3
  · rw [norm_iteratedFDeriv_one, hf_fd, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos two_pos hD_pos), pow_one]
    have h1 : ‖innerSL ℝ (u - z0)‖ ≤ ‖u - z0‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => by
        simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm (u - z0) w
    calc (2 / D) * ‖innerSL ℝ (u - z0)‖ ≤ (2 / D) * R2 :=
          mul_le_mul_of_nonneg_left (h1.trans hu) (div_nonneg two_pos.le hD_pos.le)
      _ = 2 * R2 / ((R2 - R1) * (R2 + R1)) := by rw [hD_fac]; ring
      _ ≤ 2 * (R2 + R1) / ((R2 - R1) * (R2 + R1)) :=
          div_le_div_of_nonneg_right (by linarith) (mul_pos ha_pos hsum_pos).le
      _ = 2 * (R2 - R1)⁻¹ := by field_simp [ha_pos.ne', hsum_pos.ne']
  · rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_one, hf_fd2, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos two_pos hD_pos)]
    calc (2 / D) * ‖(innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ)‖ ≤ 2 / D := by
          nlinarith [div_nonneg two_pos.le hD_pos.le]
      _ = 2 / ((R2 - R1) * (R2 + R1)) := by rw [hD_fac]
      _ ≤ 2 / ((R2 - R1) * (R2 - R1)) :=
          div_le_div_of_nonneg_left two_pos.le (mul_pos ha_pos ha_pos) (by nlinarith)
      _ ≤ 4 / ((R2 - R1) * (R2 - R1)) :=
          div_le_div_of_nonneg_right (by norm_num) (mul_pos ha_pos ha_pos).le
      _ = (2 * (R2 - R1)⁻¹) ^ 2 := by field_simp [ha_pos.ne']; ring
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
    have h0 : ‖iteratedFDeriv ℝ (m + 3) f u‖ = 0 := by
      rw [show m + 3 = (m + 2) + 1 from rfl, ← norm_iteratedFDeriv_fderiv,
        show m + 2 = (m + 1) + 1 from rfl, ← norm_iteratedFDeriv_fderiv,
        hf_fd2, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
    rw [h0]; positivity

private lemma radialCut_properties {d : ℕ} {M_θ : ℝ} (hMθ : 1 ≤ M_θ)
    (hθ_bd : ∀ k ≤ 4, ∀ t : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ M_θ)
    (z0 : E d) (R1 R2 : ℝ) (hR1 : 0 < R1) (hR12 : R1 < R2) :
    ContDiff ℝ (⊤ : ℕ∞) (radialCut z0 R1 R2) ∧
    (∀ u, 0 ≤ radialCut z0 R1 R2 u ∧ radialCut z0 R1 R2 u ≤ 1) ∧
    (∀ u, ‖u - z0‖ ≤ R1 → radialCut z0 R1 R2 u = 1) ∧
    (∀ u, R2 ≤ ‖u - z0‖ → radialCut z0 R1 R2 u = 0) ∧
    (∀ k ≤ 4, ∀ u : E d,
      ‖iteratedFDeriv ℝ k (radialCut z0 R1 R2) u‖ ≤ (384 * M_θ) * (R2 - R1) ^ (-(k : ℤ))) := by
  let D : ℝ := R2 ^ 2 - R1 ^ 2
  have ha_pos : 0 < R2 - R1 := by linarith
  have hD_pos : 0 < D := by
    have : D = (R2 - R1) * (R2 + R1) := by dsimp [D]; ring
    rw [this]; exact mul_pos ha_pos (by linarith)
  let f : E d → ℝ := fun u => (inner ℝ (u - z0) (u - z0) - R1 ^ 2) / D
  have hcut_eq : ∀ u : E d, radialCut z0 R1 R2 u = 1 - Real.smoothTransition (f u) := fun u => by
    simp only [radialCut, f, D, real_inner_self_eq_norm_sq]
  have hf_s : ContDiff ℝ (⊤ : ℕ∞) f :=
    (((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).sub
      contDiff_const).div_const D
  have hcut_s : ContDiff ℝ (⊤ : ℕ∞) (radialCut z0 R1 R2) := by
    rw [show radialCut z0 R1 R2 = fun u => 1 - Real.smoothTransition (f u) from funext hcut_eq]
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp hf_s)
  refine ⟨hcut_s, ?_, ?_, ?_, ?_⟩
  · intro u; rw [hcut_eq]
    exact ⟨by linarith [Real.smoothTransition.le_one (f u)],
           by linarith [Real.smoothTransition.nonneg (f u)]⟩
  · intro u hu; rw [hcut_eq]
    have hf0 : f u ≤ 0 := by
      dsimp [f]; rw [real_inner_self_eq_norm_sq]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (u - z0)]) hD_pos.le
    rw [Real.smoothTransition.zero_of_nonpos hf0, sub_zero]
  · intro u hu; rw [hcut_eq]
    have hf1 : 1 ≤ f u := by
      dsimp [f]; rw [real_inner_self_eq_norm_sq, one_le_div hD_pos]
      dsimp [D]; nlinarith [norm_nonneg (u - z0)]
    rw [Real.smoothTransition.one_of_one_le hf1, sub_self]
  · intro k hk u
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hcut_eq]
      simp only [CharP.cast_eq_zero, neg_zero, zpow_zero, mul_one]
      rw [abs_of_nonneg (by linarith [Real.smoothTransition.le_one (f u)])]
      linarith [Real.smoothTransition.nonneg (f u)]
    | succ k' =>
      have hrew_sub : iteratedFDeriv ℝ (k' + 1) (radialCut z0 R1 R2) u =
          -iteratedFDeriv ℝ (k' + 1) (Real.smoothTransition ∘ f) u := by
        rw [show radialCut z0 R1 R2 = (fun _ : E d => (1 : ℝ)) - (Real.smoothTransition ∘ f) from funext hcut_eq]
        have h1 := iteratedFDeriv_sub_apply (x := u) (i := k' + 1)
          (contDiffAt_const (c := (1 : ℝ)))
          (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hf_s).contDiffAt.of_le (by simp))
        have h0 : iteratedFDeriv ℝ (k' + 1) (fun _ : E d => (1 : ℝ)) u = 0 := by
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
        rw [h1, h0, zero_sub]
      rw [hrew_sub, norm_neg]
      by_cases hlt : ‖u - z0‖ < R1
      · have hev : (Real.smoothTransition ∘ f) =ᶠ[𝓝 u] 0 := by
          have hopen : IsOpen {y : E d | ‖y - z0‖ < R1} :=
            isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
          filter_upwards [hopen.mem_nhds hlt] with y hy
          have hfy : f y ≤ 0 := by
            dsimp [f]; rw [real_inner_self_eq_norm_sq]
            exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (y - z0)]) hD_pos.le
          exact Real.smoothTransition.zero_of_nonpos hfy
        rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev (k' + 1), norm_zero]
        exact mul_nonneg (by positivity) (zpow_nonneg ha_pos.le _)
      · by_cases hgt : R2 < ‖u - z0‖
        · have hev : (Real.smoothTransition ∘ f) =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
            have hopen : IsOpen {y : E d | R2 < ‖y - z0‖} :=
              isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
            filter_upwards [hopen.mem_nhds hgt] with y hy
            have hfy : 1 ≤ f y := by
              dsimp [f]; rw [real_inner_self_eq_norm_sq, one_le_div hD_pos]
              dsimp [D]; nlinarith [norm_nonneg (y - z0)]
            exact Real.smoothTransition.one_of_one_le hfy
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev (k' + 1)).eq_of_nhds,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero]
          exact mul_nonneg (by positivity) (zpow_nonneg ha_pos.le _)
        · have hu_le : ‖u - z0‖ ≤ R2 := le_of_not_gt hgt
          have hθk : ContDiff ℝ (k' + 1 : ℕ) Real.smoothTransition :=
            Real.smoothTransition.contDiff
          have hfk : ContDiff ℝ (k' + 1 : ℕ) f := hf_s.of_le (by simp)
          have hcomp := norm_iteratedFDerivWithin_comp_le hθk.contDiffOn hfk.contDiffOn le_rfl
            uniqueDiffOn_univ uniqueDiffOn_univ (mapsTo_univ _ _) (mem_univ u)
            (fun i hi => by rw [iteratedFDerivWithin_univ]; exact hθ_bd i (by omega) (f u))
            (fun i h1 _ => by
              rw [iteratedFDerivWithin_univ]
              exact quad_iteratedFDeriv_bounds z0 R1 R2 hR1 hR12 hu_le h1)
          rw [iteratedFDerivWithin_univ] at hcomp
          have hfac_pow : ((k' + 1).factorial : ℝ) * (2 : ℝ) ^ (k' + 1) ≤ 384 := by
            have hk_c : k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 := by omega
            rcases hk_c with rfl | rfl | rfl | rfl <;> norm_num [Nat.factorial]
          have hinv_pow : ((R2 - R1)⁻¹) ^ (k' + 1) = (R2 - R1) ^ (-((k' + 1 : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_natCast, inv_pow]
          calc ‖iteratedFDeriv ℝ (k' + 1) (Real.smoothTransition ∘ f) u‖
              ≤ ((k' + 1).factorial : ℝ) * M_θ * (2 * (R2 - R1)⁻¹) ^ (k' + 1) := hcomp
            _ = (((k' + 1).factorial : ℝ) * (2 : ℝ) ^ (k' + 1)) * (M_θ * ((R2 - R1)⁻¹) ^ (k' + 1)) := by
                rw [mul_pow]; ring
            _ ≤ 384 * (M_θ * ((R2 - R1)⁻¹) ^ (k' + 1)) :=
                mul_le_mul_of_nonneg_right hfac_pow (by positivity)
            _ = (384 * M_θ) * (R2 - R1) ^ (-((k' + 1 : ℕ) : ℤ)) := by rw [hinv_pow]; ring

private structure PouData (d : ℕ) where
  φ : Ed d → ℝ
  C : ℝ
  hC : 1 ≤ C
  hs : ContDiff ℝ (⊤ : ℕ∞) φ
  hsupp : ∀ y : Ed d, (∃ i : Fin d, 1 ≤ |y.ofLp i|) → φ y = 0
  hbd : ∀ k ≤ 4, ∀ y : Ed d, ‖iteratedFDeriv ℝ k φ y‖ ≤ C
  hcover : ∀ (t R : ℝ) (z0 : Ed d), 0 < t → 0 < R →
    ∃ G : Finset (Fin d → ℤ),
      (G.card : ℝ) ≤ (2 * (R / t + 3)) ^ d ∧
      (∀ y ∈ Metric.closedBall z0 R,
        ∑ p ∈ G, φ (t⁻¹ • (y - t • WithLp.toLp 2 (fun i => (p i : ℝ)))) = 1) ∧
      (∀ y ∈ Metric.closedBall z0 R, ∀ p : Fin d → ℤ, p ∉ G →
        φ (t⁻¹ • (y - t • WithLp.toLp 2 (fun i => (p i : ℝ)))) = 0)

private lemma exists_pouData (d : ℕ) (hd : 1 ≤ d) : Nonempty (PouData d) := by
  obtain ⟨φ, _, _, hφ_s, _, hφ_supp, _, hφ_cover⟩ := exists_smooth_pou d hd
  have hexM : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Ed d, ‖iteratedFDeriv ℝ k φ y‖ ≤ M := by
    intro k
    have hcont : Continuous (iteratedFDeriv ℝ k φ) := hφ_s.continuous_iteratedFDeriv (by simp)
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Ed d) ((d : ℝ) + 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ Metric.closedBall (0 : Ed d) ((d : ℝ) + 1)
    · exact (hM0 y hy).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      have hopen : IsOpen {z : Ed d | (d : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hev : φ =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen.mem_nhds (by linarith : (d : ℝ) < ‖y‖)] with z hz
        have hex_i : ∃ i : Fin d, 1 < |z.ofLp i| := by
          by_contra hall; push Not at hall
          have hsq : ‖z‖ ^ 2 ≤ (d : ℝ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hsum : ∑ i : Fin d, ‖z.ofLp i‖ ^ 2 ≤ (d : ℝ) := by
              calc ∑ i : Fin d, ‖z.ofLp i‖ ^ 2
                  ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                    rw [Real.norm_eq_abs]; nlinarith [hall i, abs_nonneg (z.ofLp i)]
                _ = (d : ℝ) := by simp
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            nlinarith
          linarith [le_of_sq_le_sq hsq (Nat.cast_nonneg d)]
        obtain ⟨i, hi⟩ := hex_i; exact hφ_supp z ⟨i, hi.le⟩
      rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev k, norm_zero]; exact le_max_right _ _
  choose Mk _ hMk using hexM
  let C_pou : ℝ := max 1 (max (Mk 0) (max (Mk 1) (max (Mk 2) (max (Mk 3) (Mk 4)))))
  refine ⟨⟨φ, C_pou, le_max_left _ _, hφ_s, hφ_supp, fun k hk y => (hMk k y).trans ?_, hφ_cover⟩⟩
  interval_cases k <;> simp [C_pou]

private lemma norm_iteratedFDeriv_pou_bump_le4 {d : ℕ} (hd : 1 ≤ d) (P : PouData d)
    {a : ℝ} (ha : 0 < a) (p : Fin d → ℤ) {k : ℕ} (hk : k ≤ 4) (x : Ed d) :
    let a_s := a / (d : ℝ)
    ‖iteratedFDeriv ℝ k (fun y : Ed d => P.φ (a_s⁻¹ • (y - a_s • latticePt d p))) x‖ ≤
      (P.C * (d : ℝ) ^ 4) * a ^ (-(k : ℤ)) := by
  intro a_s
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have has_pos : 0 < a_s := div_pos ha hd_pos
  have hC0 : 0 ≤ P.C := by linarith [P.hC]
  let L : Ed d →L[ℝ] Ed d := a_s⁻¹ • ContinuousLinearMap.id ℝ (Ed d)
  have hfun : (fun y : Ed d => P.φ (a_s⁻¹ • (y - a_s • latticePt d p))) =
      (fun z : Ed d => P.φ (z + (-latticePt d p))) ∘ L := by
    funext y
    simp only [Function.comp_apply, L, smul_apply, ContinuousLinearMap.id_apply]
    congr 1; rw [smul_sub, smul_smul, inv_mul_cancel₀ has_pos.ne', one_smul, sub_eq_add_neg]
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun z : Ed d => P.φ (z + -latticePt d p)) :=
    P.hs.comp (contDiff_id.add contDiff_const)
  rw [hfun, L.iteratedFDeriv_comp_right hshift x (by simp), iteratedFDeriv_comp_add_right]
  have hL_norm : ‖L‖ ≤ a_s⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr has_pos.le) fun v => by
      simp [L, norm_smul, abs_of_pos has_pos]
  have hcomp : ‖(iteratedFDeriv ℝ k P.φ (L x + -latticePt d p)).compContinuousLinearMap fun _ => L‖ ≤
      ‖iteratedFDeriv ℝ k P.φ (L x + -latticePt d p)‖ * ‖L‖ ^ k :=
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by simp)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpow_d : (d : ℝ) ^ k ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 hk
  have hpow_as : (a_s⁻¹) ^ k = (d : ℝ) ^ k * a ^ (-(k : ℤ)) := by
    simp only [a_s, zpow_neg, zpow_natCast]; rw [inv_div, div_pow, div_eq_mul_inv]
  calc ‖(iteratedFDeriv ℝ k P.φ (L x + -latticePt d p)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ k P.φ (L x + -latticePt d p)‖ * ‖L‖ ^ k := hcomp
    _ ≤ P.C * (a_s⁻¹) ^ k := mul_le_mul (P.hbd k hk _)
        (pow_le_pow_left₀ (norm_nonneg _) hL_norm k) (by positivity) hC0
    _ = P.C * ((d : ℝ) ^ k * a ^ (-(k : ℤ))) := by rw [hpow_as]
    _ ≤ (P.C * (d : ℝ) ^ 4) * a ^ (-(k : ℤ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_d (zpow_nonneg ha.le _)) hC0

/-! ### Section 2: Refined Smooth Count Bound (Section 16) -/

private lemma exists_dyadic_top {r0 lim : ℝ} (hr0 : 0 < r0) (hle : r0 ≤ lim) :
    ∃ M : ℕ, (2 : ℝ) ^ M * r0 ≤ lim ∧ lim < (2 : ℝ) ^ (M + 1) * r0 := by
  have hex : ∃ n : ℕ, lim < (2 : ℝ) ^ n * r0 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (lim / r0)
    refine ⟨n, ?_⟩
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    exact (div_lt_iff₀ hr0).mp (lt_of_lt_of_le hn h1)
  let n0 := Nat.find hex
  have hn0 : lim < (2 : ℝ) ^ n0 * r0 := Nat.find_spec hex
  have hn0_pos : 0 < n0 := by
    by_contra h0; have : n0 = 0 := by omega
    rw [this, pow_zero, one_mul] at hn0; linarith
  refine ⟨n0 - 1, ?_, by rwa [Nat.sub_add_cancel hn0_pos]⟩
  by_contra hgt; push Not at hgt
  exact Nat.find_min hex (by omega : n0 - 1 < n0) hgt

private lemma refined_near_piece {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {c0 C21 C_near M_θ a B : ℝ} (hc0_le : c0 ≤ 1 / 16)
    (hC21_pos : 0 < C21) (hCnear_pos : 0 < C_near) (hMθ : 1 ≤ M_θ)
    (hθ_bd : ∀ k ≤ 4, ∀ t : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ M_θ)
    {x : Fin N → Sphere d} (z0 : Sphere d)
    (hha : hScale d N ≤ a) (hac0 : a ≤ c0 / 32) (hB : 0 ≤ B)
    {φ : E d → ℝ}
    (hGn_cd : ContDiffOn ℝ 2 (G_near d z0 φ) (Metric.ball z0.1 (1 / 4)))
    (hGn_bd : ∀ y ∈ Metric.ball z0.1 (1 / 4), ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (G_near d z0 φ) y‖ ≤ C_near * B * a ^ (-(k : ℤ) - 1))
    (hPot : ∀ {r B' : ℝ}, hScale d N ≤ r → r ≤ c0 → 0 ≤ B' →
      ∀ {ψ : E d → ℝ}, ContDiff ℝ 2 ψ →
        (∀ ζ : Sphere d, r < ‖ζ.1 - z0.1‖ → ψ ζ.1 = 0) →
        (∀ k ≤ 2, ∀ u : E d, ‖iteratedFDeriv ℝ k ψ u‖ ≤ B' * r ^ (-(k : ℤ))) →
        |∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * ψ y.1 ∂(σ d)| ≤
          C21 * B' * (N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d * (r / hScale d N) ^ (-(1 : ℝ) / 80)) :
    let ψ0 : E d → ℝ := (Metric.ball z0.1 (1 / 4)).indicator
      (fun u => radialCut z0.1 (4 * a) (8 * a) u * G_near d z0 φ u)
    ContDiff ℝ 2 ψ0 ∧
    (∀ y : Sphere d, ψ0 y.1 = radialCut z0.1 (4 * a) (8 * a) y.1 * G_op d φ y) ∧
    |∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * ψ0 y.1 ∂(σ d)| ≤
      (C21 * (1024 * (384 * M_θ) * C_near) * (8 : ℝ) ^ d) * B *
        (a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80) := by
  intro ψ0
  have hh_pos : 0 < hScale d N := hScale_pos (by omega)
  have ha_pos : 0 < a := lt_of_lt_of_le hh_pos hha
  have hcut := radialCut_properties hMθ hθ_bd z0.1 (4 * a) (8 * a) (by positivity) (by linarith)
  rw [show 8 * a - 4 * a = 4 * a by ring] at hcut
  have hcov : Metric.ball z0.1 (1 / 4) ∪ {u : E d | 8 * a < ‖u - z0.1‖} = Set.univ := by
    ext u; simp only [mem_union, Metric.mem_ball, dist_eq_norm, mem_ofPred_eq, mem_univ, iff_true]
    by_cases h : ‖u - z0.1‖ < 1 / 4
    · exact Or.inl h
    · right; linarith [le_of_not_gt h]
  have hcut_bd : ∀ k ≤ 2, ∀ u ∈ Metric.ball z0.1 (1 / 4),
      ‖iteratedFDeriv ℝ k (radialCut z0.1 (4 * a) (8 * a)) u‖ ≤
        (4 * (384 * M_θ)) * (8 * a) ^ (-(k : ℤ)) := fun k hk u _ => by
    have hsc := zpow_neg_scale_le (by positivity : 0 < 4 * a) (by positivity : 0 < 8 * a)
      (by norm_num : (1 : ℝ) ≤ 2) (by linarith) hk
    calc ‖iteratedFDeriv ℝ k (radialCut z0.1 (4 * a) (8 * a)) u‖
        ≤ 384 * M_θ * (4 * a) ^ (-(k : ℤ)) := hcut.2.2.2.2 k (by omega) u
      _ ≤ 384 * M_θ * ((2 : ℝ) ^ 2 * (8 * a) ^ (-(k : ℤ))) :=
          mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = (4 * (384 * M_θ)) * (8 * a) ^ (-(k : ℤ)) := by ring
  have hGn_bd' : ∀ k ≤ 2, ∀ u ∈ Metric.ball z0.1 (1 / 4),
      ‖iteratedFDeriv ℝ k (G_near d z0 φ) u‖ ≤
        (64 * C_near * B * a⁻¹) * (8 * a) ^ (-(k : ℤ)) := fun k hk u hu => by
    have h1 := hGn_bd u hu k hk
    have hsp : a ^ (-(k : ℤ) - 1) = a⁻¹ * a ^ (-(k : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ ha_pos.ne', zpow_neg_one, mul_comm]
    have hsc := zpow_neg_scale_le ha_pos (by positivity : 0 < 8 * a)
      (by norm_num : (1 : ℝ) ≤ 8) (by linarith) hk
    rw [hsp] at h1
    calc ‖iteratedFDeriv ℝ k (G_near d z0 φ) u‖
        ≤ C_near * B * (a⁻¹ * a ^ (-(k : ℤ))) := h1
      _ ≤ C_near * B * (a⁻¹ * ((8 : ℝ) ^ 2 * (8 * a) ^ (-(k : ℤ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc (by positivity)) (by positivity)
      _ = (64 * C_near * B * a⁻¹) * (8 * a) ^ (-(k : ℤ)) := by ring
  obtain ⟨hψ0_cd, hψ0_s, hψ0_t, hψ0_bd⟩ := contDiff_mul_indicator
    Metric.isOpen_ball (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm) hcov
    (hcut.1.of_le (by simp)) hGn_cd (fun u hu => hcut.2.2.2.1 u (le_of_lt hu))
    (by positivity) (by positivity) (by positivity) hcut_bd hGn_bd'
  refine ⟨hψ0_cd, fun y => ?_, ?_⟩
  · by_cases hy : y.1 ∈ Metric.ball z0.1 (1 / 4)
    · dsimp only [ψ0]; rw [hψ0_s y.1 hy, G_near_eq_G_op z0 y (Metric.ball_subset_ball (by norm_num) hy) φ]
    · have hgt : 8 * a < ‖y.1 - z0.1‖ := by
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy; linarith
      dsimp only [ψ0]; rw [hψ0_t y.1 hgt, hcut.2.2.2.1 y.1 hgt.le, zero_mul]
  · have hpot := hPot (r := 8 * a) (B' := 1024 * (384 * M_θ) * C_near * B * a⁻¹)
      (by linarith) (by linarith) (by positivity) hψ0_cd
      (fun ζ hζ => hψ0_t ζ.1 hζ) (fun k hk u => (hψ0_bd k hk u).trans_eq (by ring))
    have h8a_pow : a⁻¹ * (N : ℝ) ^ (1 - 1 / (d : ℝ)) * (8 * a) ^ d =
        (8 : ℝ) ^ d * (a / hScale d N) ^ (d - 1) := by
      rw [← inv_hScale_pow_sub_one hd (by omega), inv_pow, mul_pow, div_pow,
        show a ^ d = a ^ (d - 1) * a by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      field_simp [ha_pos.ne', hh_pos.ne']
    have hrew : C21 * (1024 * (384 * M_θ) * C_near * B * a⁻¹) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) *
          (8 * a) ^ d * (8 * a / hScale d N) ^ (-(1 : ℝ) / 80) =
        (C21 * (1024 * (384 * M_θ) * C_near) * (8 : ℝ) ^ d) * B *
          ((a / hScale d N) ^ (d - 1) * (8 * a / hScale d N) ^ (-(1 : ℝ) / 80)) := by
      rw [show C21 * (1024 * (384 * M_θ) * C_near * B * a⁻¹) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) *
            (8 * a) ^ d = C21 * (1024 * (384 * M_θ) * C_near) * B *
            (a⁻¹ * (N : ℝ) ^ (1 - 1 / (d : ℝ)) * (8 * a) ^ d) by ring, h8a_pow]; ring
    exact hpot.trans (hrew ▸ mul_le_mul_of_nonneg_left
      (rpow_scale_reduce hd hh_pos ha_pos (by linarith)) (by positivity))

private lemma refined_annulus_piece {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {c0 C21 C_far M_θ a ρ B : ℝ}
    (hC21_pos : 0 < C21) (hCfar_pos : 0 < C_far) (hMθ : 1 ≤ M_θ)
    (hθ_bd : ∀ k ≤ 4, ∀ t : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ M_θ)
    {x : Fin N → Sphere d} (z0 : Sphere d)
    (hha : hScale d N ≤ a) (h4a : 4 * a ≤ ρ) (h4ρ : 4 * ρ ≤ c0) (hB : 0 ≤ B)
    {φ : E d → ℝ}
    (hGf_cd : ContDiffOn ℝ 2 (G_far d φ) {u : E d | ρ / 2 < ‖u - z0.1‖})
    (hGf_eq : ∀ y : Sphere d, ρ / 2 < ‖y.1 - z0.1‖ → G_far d φ y.1 = G_op d φ y)
    (hGf_bd : ∀ y : E d, ρ / 2 < ‖y - z0.1‖ → ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (G_far d φ) y‖ ≤ C_far * B * a ^ d * ρ ^ (-(d : ℤ) - 1 - (k : ℤ)))
    (hPot : ∀ {r B' : ℝ}, hScale d N ≤ r → r ≤ c0 → 0 ≤ B' →
      ∀ {ψ : E d → ℝ}, ContDiff ℝ 2 ψ →
        (∀ ζ : Sphere d, r < ‖ζ.1 - z0.1‖ → ψ ζ.1 = 0) →
        (∀ k ≤ 2, ∀ u : E d, ‖iteratedFDeriv ℝ k ψ u‖ ≤ B' * r ^ (-(k : ℤ))) →
        |∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * ψ y.1 ∂(σ d)| ≤
          C21 * B' * (N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d * (r / hScale d N) ^ (-(1 : ℝ) / 80)) :
    let ψm : E d → ℝ := {u : E d | ρ / 2 < ‖u - z0.1‖}.indicator
      (fun u => (radialCut z0.1 (2 * ρ) (4 * ρ) u - radialCut z0.1 ρ (2 * ρ) u) * G_far d φ u)
    ContDiff ℝ 2 ψm ∧
    (∀ y : Sphere d, ψm y.1 =
      (radialCut z0.1 (2 * ρ) (4 * ρ) y.1 - radialCut z0.1 ρ (2 * ρ) y.1) * G_op d φ y) ∧
    |∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * ψm y.1 ∂(σ d)| ≤
      (C21 * (2048 * (384 * M_θ) * C_far) * (4 : ℝ) ^ d) * B *
        (a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80) * (a / ρ) := by
  intro ψm
  have hh_pos : 0 < hScale d N := hScale_pos (by omega)
  have ha_pos : 0 < a := lt_of_lt_of_le hh_pos hha
  have hρ_pos : 0 < ρ := by linarith
  have hc1 := radialCut_properties hMθ hθ_bd z0.1 ρ (2 * ρ) hρ_pos (by linarith)
  have hc2 := radialCut_properties hMθ hθ_bd z0.1 (2 * ρ) (4 * ρ) (by positivity) (by linarith)
  rw [show 2 * ρ - ρ = ρ by ring] at hc1
  rw [show 4 * ρ - 2 * ρ = 2 * ρ by ring] at hc2
  let η : E d → ℝ := fun u => radialCut z0.1 (2 * ρ) (4 * ρ) u - radialCut z0.1 ρ (2 * ρ) u
  have hcov : {u : E d | ρ / 2 < ‖u - z0.1‖} ∪ Metric.ball z0.1 ρ = Set.univ := by
    ext u; simp only [mem_union, mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, mem_univ, iff_true]
    by_cases h : ‖u - z0.1‖ < ρ
    · exact Or.inr h
    · left; linarith [le_of_not_gt h]
  have hη_in : ∀ u ∈ Metric.ball z0.1 ρ, η u = 0 := fun u hu => by
    rw [Metric.mem_ball, dist_eq_norm] at hu
    dsimp [η]; rw [hc2.2.2.1 u (by linarith), hc1.2.2.1 u hu.le, sub_self]
  have hη_out : ∀ u : E d, 4 * ρ < ‖u - z0.1‖ → η u = 0 := fun u hu => by
    dsimp [η]; rw [hc2.2.2.2.1 u hu.le, hc1.2.2.2.1 u (by linarith), sub_self]
  have hη_bd : ∀ k ≤ 2, ∀ u ∈ {u : E d | ρ / 2 < ‖u - z0.1‖},
      ‖iteratedFDeriv ℝ k η u‖ ≤ (32 * (384 * M_θ)) * (4 * ρ) ^ (-(k : ℤ)) := fun k hk u _ => by
    have hsub := iteratedFDeriv_sub_apply (x := u) (i := k)
      (hc2.1.contDiffAt.of_le (by simp)) (hc1.1.contDiffAt.of_le (by simp))
    have hsc2 := zpow_neg_scale_le (by positivity : 0 < 2 * ρ) (by positivity : 0 < 4 * ρ)
      (by norm_num : (1 : ℝ) ≤ 2) (by linarith) hk
    have hsc1 := zpow_neg_scale_le hρ_pos (by positivity : 0 < 4 * ρ)
      (by norm_num : (1 : ℝ) ≤ 4) (by linarith) hk
    change ‖iteratedFDeriv ℝ k (radialCut z0.1 (2 * ρ) (4 * ρ) -
      radialCut z0.1 ρ (2 * ρ)) u‖ ≤ _
    rw [hsub]
    have hb2 := (hc2.2.2.2.2 k (by omega) u).trans (mul_le_mul_of_nonneg_left hsc2 (by positivity))
    have hb1 := (hc1.2.2.2.2 k (by omega) u).trans (mul_le_mul_of_nonneg_left hsc1 (by positivity))
    have hnn : 0 ≤ (384 * M_θ) * (4 * ρ) ^ (-(k : ℤ)) :=
      mul_nonneg (by positivity) (zpow_nonneg (by positivity) _)
    calc ‖iteratedFDeriv ℝ k (radialCut z0.1 (2 * ρ) (4 * ρ)) u -
          iteratedFDeriv ℝ k (radialCut z0.1 ρ (2 * ρ)) u‖
        ≤ ‖iteratedFDeriv ℝ k (radialCut z0.1 (2 * ρ) (4 * ρ)) u‖ +
          ‖iteratedFDeriv ℝ k (radialCut z0.1 ρ (2 * ρ)) u‖ := norm_sub_le _ _
      _ ≤ (32 * (384 * M_θ)) * (4 * ρ) ^ (-(k : ℤ)) := by nlinarith
  have hGf_bd' : ∀ k ≤ 2, ∀ u ∈ {u : E d | ρ / 2 < ‖u - z0.1‖},
      ‖iteratedFDeriv ℝ k (G_far d φ) u‖ ≤
        (16 * C_far * B * a ^ d * ρ ^ (-(d : ℤ) - 1)) * (4 * ρ) ^ (-(k : ℤ)) := fun k hk u hu => by
    have h1 := hGf_bd u hu k hk
    have hsp : ρ ^ (-(d : ℤ) - 1 - (k : ℤ)) = ρ ^ (-(d : ℤ) - 1) * ρ ^ (-(k : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ hρ_pos.ne']
    have hsc := zpow_neg_scale_le hρ_pos (by positivity : 0 < 4 * ρ)
      (by norm_num : (1 : ℝ) ≤ 4) (by linarith) hk
    rw [hsp] at h1
    calc ‖iteratedFDeriv ℝ k (G_far d φ) u‖
        ≤ C_far * B * a ^ d * (ρ ^ (-(d : ℤ) - 1) * ρ ^ (-(k : ℤ))) := h1
      _ ≤ C_far * B * a ^ d * (ρ ^ (-(d : ℤ) - 1) * ((4 : ℝ) ^ 2 * (4 * ρ) ^ (-(k : ℤ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc (zpow_nonneg hρ_pos.le _)) (by positivity)
      _ = (16 * C_far * B * a ^ d * ρ ^ (-(d : ℤ) - 1)) * (4 * ρ) ^ (-(k : ℤ)) := by ring
  have hs_open : IsOpen {u : E d | ρ / 2 < ‖u - z0.1‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  obtain ⟨hψm_cd, hψm_s, hψm_t, hψm_bd⟩ := contDiff_mul_indicator
    hs_open Metric.isOpen_ball hcov
    ((hc2.1.sub hc1.1).of_le (by simp)) hGf_cd hη_in
    (by positivity) (mul_nonneg (by positivity) (zpow_nonneg hρ_pos.le _)) (by positivity)
    hη_bd hGf_bd'
  refine ⟨hψm_cd, fun y => ?_, ?_⟩
  · by_cases hy : ρ / 2 < ‖y.1 - z0.1‖
    · dsimp only [ψm]; rw [hψm_s y.1 hy, hGf_eq y hy]
    · have hin : y.1 ∈ Metric.ball z0.1 ρ := by
        rw [Metric.mem_ball, dist_eq_norm]; linarith [le_of_not_gt hy]
      dsimp only [ψm]; rw [hψm_t y.1 hin]; change 0 = η y.1 * _; rw [hη_in y.1 hin, zero_mul]
  · have hpot := hPot (r := 4 * ρ)
      (B' := 2048 * (384 * M_θ) * C_far * B * a ^ d * ρ ^ (-(d : ℤ) - 1))
      (by linarith) h4ρ (mul_nonneg (by positivity) (zpow_nonneg hρ_pos.le _))
      hψm_cd (fun ζ hζ => by
        rw [hψm_s ζ.1 (show ρ / 2 < ‖ζ.1 - z0.1‖ by linarith)]
        change η ζ.1 * _ = 0
        rw [hη_out ζ.1 hζ, zero_mul])
      (fun k hk u => (hψm_bd k hk u).trans_eq (by ring))
    have halg : a ^ d * ρ ^ (-(d : ℤ) - 1) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) * (4 * ρ) ^ d =
        (4 : ℝ) ^ d * (a / hScale d N) ^ (d - 1) * (a / ρ) := by
      rw [← inv_hScale_pow_sub_one hd (by omega), inv_pow, mul_pow, div_pow,
        show -(d : ℤ) - 1 = -((d + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, pow_succ, mul_inv,
        show a ^ d = a ^ (d - 1) * a by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      field_simp [hρ_pos.ne', hh_pos.ne']
    have hrew : C21 * (2048 * (384 * M_θ) * C_far * B * a ^ d * ρ ^ (-(d : ℤ) - 1)) *
          (N : ℝ) ^ (1 - 1 / (d : ℝ)) * (4 * ρ) ^ d * (4 * ρ / hScale d N) ^ (-(1 : ℝ) / 80) =
        (C21 * (2048 * (384 * M_θ) * C_far) * (4 : ℝ) ^ d) * B *
          ((a / hScale d N) ^ (d - 1) * (4 * ρ / hScale d N) ^ (-(1 : ℝ) / 80)) * (a / ρ) := by
      rw [show C21 * (2048 * (384 * M_θ) * C_far * B * a ^ d * ρ ^ (-(d : ℤ) - 1)) *
            (N : ℝ) ^ (1 - 1 / (d : ℝ)) * (4 * ρ) ^ d =
          C21 * (2048 * (384 * M_θ) * C_far) * B *
            (a ^ d * ρ ^ (-(d : ℤ) - 1) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) * (4 * ρ) ^ d) by ring,
        halg]; ring
    exact hpot.trans (hrew ▸ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_scale_reduce hd hh_pos ha_pos (by linarith)) (by positivity))
      (div_nonneg ha_pos.le hρ_pos.le))

private lemma refined_tail_piece {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {c0 C_far C_L1 M_θ a RM B : ℝ}
    (hc0_pos : 0 < c0) (hCfar_pos : 0 < C_far) (hCL1_pos : 0 < C_L1) (hMθ : 1 ≤ M_θ)
    (hθ_bd : ∀ k ≤ 4, ∀ t : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ M_θ)
    {x : Fin N → Sphere d} (z0 : Sphere d)
    (ha_pos : 0 < a) (hc0_lt : c0 / 4 < RM) (hB : 0 ≤ B)
    {φ : E d → ℝ}
    (hGf_cd : ContDiffOn ℝ 2 (G_far d φ) {u : E d | RM / 2 < ‖u - z0.1‖})
    (hGf_eq : ∀ y : Sphere d, RM / 2 < ‖y.1 - z0.1‖ → G_far d φ y.1 = G_op d φ y)
    (hGf_bd : ∀ y : E d, RM / 2 < ‖y - z0.1‖ → ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (G_far d φ) y‖ ≤ C_far * B * a ^ d * RM ^ (-(d : ℤ) - 1 - (k : ℤ)))
    (hL1_whole : ∫ y : Sphere d, |U_full d N x y.1 - (N : ℝ)| ∂(σ d) ≤
      C_L1 * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * (2 : ℝ) ^ d + 2))
    (hF_int : Integrable (fun y : Sphere d => U_full d N x y.1 - (N : ℝ)) (σ d)) :
    let ψt : E d → ℝ := {u : E d | RM / 2 < ‖u - z0.1‖}.indicator
      (fun u => (1 - radialCut z0.1 RM (2 * RM) u) * G_far d φ u)
    Continuous ψt ∧
    (∀ y : Sphere d, ψt y.1 = (1 - radialCut z0.1 RM (2 * RM) y.1) * G_op d φ y) ∧
    |∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * ψt y.1 ∂(σ d)| ≤
      (C_far * (c0 / 4) ^ (-(d : ℤ) - 1) * C_L1 * ((2 : ℝ) ^ d + 2)) * B *
        (a * (a / hScale d N) ^ (d - 1)) := by
  intro ψt
  have hh_pos : 0 < hScale d N := hScale_pos (by omega)
  have hRM_pos : 0 < RM := by linarith
  have hcM := radialCut_properties hMθ hθ_bd z0.1 RM (2 * RM) hRM_pos (by linarith)
  have hψt_cont : Continuous ψt := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hlt : ‖u - z0.1‖ < RM
    · have hev : ψt =ᶠ[𝓝 u] 0 := by
        filter_upwards [(Metric.isOpen_ball (x := z0.1) (ε := RM)).mem_nhds
          (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)] with y hy
        rw [Metric.mem_ball, dist_eq_norm] at hy
        dsimp only [ψt]
        by_cases hgt : RM / 2 < ‖y - z0.1‖
        · rw [Set.indicator_of_mem hgt, hcM.2.2.1 y hy.le, sub_self, zero_mul]; rfl
        · exact Set.indicator_of_notMem hgt _
      exact continuousAt_const.congr hev.symm
    · have hgt : RM / 2 < ‖u - z0.1‖ := by linarith [le_of_not_gt hlt]
      have hopen : IsOpen {y : E d | RM / 2 < ‖y - z0.1‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hev : ψt =ᶠ[𝓝 u] fun y => (1 - radialCut z0.1 RM (2 * RM) y) * G_far d φ y := by
        filter_upwards [hopen.mem_nhds hgt] with y hy; exact Set.indicator_of_mem hy _
      exact ((continuous_const.sub hcM.1.continuous).continuousAt.mul
        (hGf_cd.continuousOn.continuousAt (hopen.mem_nhds hgt))).congr hev.symm
  refine ⟨hψt_cont, fun y => ?_, ?_⟩
  · dsimp only [ψt]
    by_cases hy : RM / 2 < ‖y.1 - z0.1‖
    · rw [Set.indicator_of_mem hy, hGf_eq y hy]
    · rw [Set.indicator_of_notMem hy, hcM.2.2.1 y.1 (by linarith [le_of_not_gt hy]), sub_self, zero_mul]
  · let M_t : ℝ := C_far * (c0 / 4) ^ (-(d : ℤ) - 1) * B * a ^ d
    have hMt_nn : 0 ≤ M_t := mul_nonneg (mul_nonneg (mul_nonneg hCfar_pos.le
      (zpow_nonneg (by positivity) _)) hB) (pow_nonneg ha_pos.le d)
    have hpt : ∀ y : Sphere d, |ψt y.1| ≤ M_t := fun y => by
      dsimp only [ψt]
      by_cases hy : RM / 2 < ‖y.1 - z0.1‖
      · rw [Set.indicator_of_mem hy, abs_mul]
        have h01 := hcM.2.1 y.1
        have hcut1 : |1 - radialCut z0.1 RM (2 * RM) y.1| ≤ 1 := by
          rw [abs_of_nonneg (by linarith)]; linarith
        have hG0 := hGf_bd y.1 hy 0 (by omega)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Int.ofNat_zero, sub_zero] at hG0
        have hRM_pow : RM ^ (-(d : ℤ) - 1) ≤ (c0 / 4) ^ (-(d : ℤ) - 1) := by
          rw [show -(d : ℤ) - 1 = -((d + 1 : ℕ) : ℤ) by omega,
            zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) hc0_lt.le _)
        calc |1 - radialCut z0.1 RM (2 * RM) y.1| * |G_far d φ y.1|
            ≤ 1 * (C_far * B * a ^ d * RM ^ (-(d : ℤ) - 1)) :=
              mul_le_mul hcut1 hG0 (abs_nonneg _) zero_le_one
          _ ≤ C_far * B * a ^ d * (c0 / 4) ^ (-(d : ℤ) - 1) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hRM_pow (by positivity)
          _ = M_t := by dsimp [M_t]; ring
      · rw [Set.indicator_of_notMem hy, abs_zero]; exact hMt_nn
    have hint_t : Integrable (fun y : Sphere d => (U_full d N x y.1 - (N : ℝ)) * ψt y.1) (σ d) :=
      (hF_int.norm.mul_const M_t).mono'
        (hF_int.aestronglyMeasurable.mul (hψt_cont.comp continuous_subtype_val).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hpt y) (norm_nonneg _))
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ y : Sphere d, ‖(U_full d N x y.1 - (N : ℝ)) * ψt y.1‖ ∂(σ d) ≤
        M_t * ∫ y : Sphere d, |U_full d N x y.1 - (N : ℝ)| ∂(σ d) := by
      rw [← integral_const_mul]
      refine integral_mono hint_t.norm (hF_int.abs.const_mul M_t) fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm M_t]
      exact mul_le_mul_of_nonneg_left (hpt y) (abs_nonneg _)
    have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      refine Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) ?_
      have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hL1' : ∫ y : Sphere d, |U_full d N x y.1 - (N : ℝ)| ∂(σ d) ≤
        C_L1 * ((2 : ℝ) ^ d + 2) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by nlinarith [hL1_whole]
    have haN : a ^ d * (N : ℝ) ^ (1 - 1 / (d : ℝ)) = a * (a / hScale d N) ^ (d - 1) := by
      rw [← inv_hScale_pow_sub_one hd (by omega), inv_pow, div_pow,
        show a ^ d = a ^ (d - 1) * a by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      field_simp [hh_pos.ne']
    calc ∫ y : Sphere d, ‖(U_full d N x y.1 - (N : ℝ)) * ψt y.1‖ ∂(σ d)
        ≤ M_t * (C_L1 * ((2 : ℝ) ^ d + 2) * (N : ℝ) ^ (1 - 1 / (d : ℝ))) :=
          hmono.trans (mul_le_mul_of_nonneg_left hL1' hMt_nn)
      _ = (C_far * (c0 / 4) ^ (-(d : ℤ) - 1) * C_L1 * ((2 : ℝ) ^ d + 2)) * B *
            (a ^ d * (N : ℝ) ^ (1 - 1 / (d : ℝ))) := by dsimp [M_t]; ring
      _ = (C_far * (c0 / 4) ^ (-(d : ℤ) - 1) * C_L1 * ((2 : ℝ) ^ d + 2)) * B *
            (a * (a / hScale d N) ^ (d - 1)) := by rw [haN]

/-- Section 16: Refined smooth count bound implied by the Eq. (21) potential average hypothesis. -/
theorem refined_smooth_count_bound {d : ℕ} (hd : 2 ≤ d) (hPot : PotentialAvgHyp d) :
    ∃ (c0 : ℝ) (N0 : ℕ) (C_ref : ℝ), 0 < c0 ∧ c0 ≤ 1 / 16 ∧ 2 ≤ N0 ∧ 0 < C_ref ∧
      ∀ {N : ℕ}, N0 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
        ∀ (z0 : Sphere d) {a B : ℝ}, hScale d N ≤ a → a ≤ c0 / 32 → 0 ≤ B →
          ∀ {φ : E d → ℝ}, ContDiff ℝ 4 φ →
            (∀ ζ : Sphere d, a < ‖ζ.1 - z0.1‖ → φ ζ.1 = 0) →
            (∀ k ≤ 4, ∀ u : E d, ‖iteratedFDeriv ℝ k φ u‖ ≤ B * a ^ (-(k : ℤ))) →
            |(∑ j : Fin N, φ (x j).1) - (N : ℝ) * ∫ y : Sphere d, φ y.1 ∂(σ d)| ≤
              C_ref * B * ((a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80) + a * (a / hScale d N) ^ (d - 1)) := by
  obtain ⟨c0, C21, N0, hc0_pos, hc0_le, hC21_pos, hN0, hPot_est⟩ := hPot
  obtain ⟨C_near, hCnear_pos, hGnear⟩ := G_near_contDiffOn_and_bounds hd
  obtain ⟨C_far, hCfar_pos, hGfar⟩ := G_far_contDiffOn_and_bounds hd
  obtain ⟨C_L1, hCL1_pos, hL1⟩ := local_L1_F_bound hd
  obtain ⟨M_θ, hMθ_ge1, hθ_bd⟩ := smoothTransition_deriv_bound4
  let C_near_tot : ℝ := C21 * (1024 * (384 * M_θ) * C_near) * (8 : ℝ) ^ d
  let C_ann_tot : ℝ := C21 * (2048 * (384 * M_θ) * C_far) * (4 : ℝ) ^ d
  let C_tail_tot : ℝ := C_far * (c0 / 4) ^ (-(d : ℤ) - 1) * C_L1 * ((2 : ℝ) ^ d + 2)
  let C_ref : ℝ := C_near_tot + C_ann_tot + C_tail_tot
  have hCtail_nn : 0 ≤ C_tail_tot := mul_nonneg (mul_nonneg (mul_nonneg hCfar_pos.le
    (zpow_nonneg (by positivity) _)) hCL1_pos.le) (by positivity)
  have hCref_pos : 0 < C_ref := by
    have h1 : 0 < C_near_tot := by dsimp [C_near_tot]; positivity
    have h2 : 0 ≤ C_ann_tot := by dsimp [C_ann_tot]; positivity
    dsimp [C_ref]; linarith
  refine ⟨c0, N0, C_ref, hc0_pos, hc0_le, hN0, hCref_pos,
    fun {N} hN {x} hx z0 {a B} hha hac0 hB {φ} hφ hφ_supp hφ_bd => ?_⟩
  have hN2 : 2 ≤ N := le_trans hN0 hN
  have hh_pos : 0 < hScale d N := hScale_pos (by omega)
  have ha_pos : 0 < a := lt_of_lt_of_le hh_pos hha
  have hφ_abs : ∀ ζ : Sphere d, |φ ζ.1| ≤ B := fun ζ => by
    have h0 := hφ_bd 0 (by omega) ζ.1
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
  rw [newton_boundary_inversion hd (hφ.of_le (by norm_num)) x]
  change |∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * G_op d φ y ∂(σ d)| ≤ _
  have hF_int : Integrable (fun y : Sphere d => U_full d N x y.1 - (N : ℝ)) (σ d) :=
    (integrable_finsetSum Finset.univ fun j _ =>
      (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
        (Eventually.of_forall fun y => by dsimp only; rw [norm_sub_rev])).sub (integrable_const (N : ℝ))
  let R : ℕ → ℝ := fun m => (2 : ℝ) ^ m * (4 * a)
  obtain ⟨M, hRM_le, hc0_lt_2RM⟩ := exists_dyadic_top (by positivity : 0 < 4 * a) (by linarith : 4 * a ≤ c0 / 2)
  have hc0_lt_RM : c0 / 4 < R M := by
    have h1 : (2 : ℝ) ^ (M + 1) * (4 * a) = 2 * R M := by dsimp [R]; rw [pow_succ']; ring
    linarith
  have h4a_le_R : ∀ m, 4 * a ≤ R m := fun m => by
    dsimp [R]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
  -- Piece 1: Near
  obtain ⟨hGn_cd, hGn_bd⟩ := hGnear z0 ha_pos (by linarith) hB hφ hφ_bd
  obtain ⟨hψ0_cd, hψ0_eq, hψ0_bd⟩ := refined_near_piece hd hN2 hc0_le hC21_pos hCnear_pos hMθ_ge1
    hθ_bd z0 hha hac0 hB hGn_cd hGn_bd (hPot_est hN hx z0)
  let ψ0 : E d → ℝ := (Metric.ball z0.1 (1 / 4)).indicator
    (fun u => radialCut z0.1 (4 * a) (8 * a) u * G_near d z0 φ u)
  -- Piece 2: Dyadic annuli
  let ψ_ann : ℕ → E d → ℝ := fun m => {u : E d | R m / 2 < ‖u - z0.1‖}.indicator
    (fun u => (radialCut z0.1 (2 * R m) (4 * R m) u - radialCut z0.1 (R m) (2 * R m) u) * G_far d φ u)
  have hann_props : ∀ m ∈ Finset.range M,
      ContDiff ℝ 2 (ψ_ann m) ∧
      (∀ y : Sphere d, ψ_ann m y.1 =
        (radialCut z0.1 (R (m + 1)) (2 * R (m + 1)) y.1 -
          radialCut z0.1 (R m) (2 * R m) y.1) * G_op d φ y) ∧
      |∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * ψ_ann m y.1 ∂(σ d)| ≤
        (C_ann_tot / 4) * B * (a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80) * (1 / 2 : ℝ) ^ m := by
    intro m hm
    have hm_lt : m < M := Finset.mem_range.mp hm
    have hRm1 : R (m + 1) = 2 * R m := by dsimp [R]; rw [pow_succ']; ring
    have h4Rm : 4 * R m ≤ c0 := by
      have hle : R (m + 1) ≤ R M := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      linarith
    obtain ⟨hGf_cd, hGf_eq, hGf_bd⟩ := hGfar z0 ha_pos (h4a_le_R m) hB hφ.continuous hφ_supp hφ_abs
    obtain ⟨hcd, heq, hbd⟩ := refined_annulus_piece hd hN2 hC21_pos hCfar_pos hMθ_ge1
      hθ_bd z0 hha (h4a_le_R m) h4Rm hB hGf_cd hGf_eq hGf_bd (hPot_est hN hx z0)
    have haR : a / R m = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by
      dsimp [R]; rw [one_div (2 : ℝ), inv_pow]; have : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [ha_pos.ne', this]
    refine ⟨hcd, fun y => ?_, ?_⟩
    · dsimp only [ψ_ann]; rw [heq y, hRm1, show 2 * (2 * R m) = 4 * R m by ring]
    · rw [haR] at hbd; exact hbd.trans_eq (by dsimp [C_ann_tot]; ring)
  -- Piece 3: Far tail
  obtain ⟨hGfM_cd, hGfM_eq, hGfM_bd⟩ := hGfar z0 ha_pos (h4a_le_R M) hB hφ.continuous hφ_supp hφ_abs
  have hL1_whole : ∫ y : Sphere d, |U_full d N x y.1 - (N : ℝ)| ∂(σ d) ≤
      C_L1 * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * (2 : ℝ) ^ d + 2) := by
    have huniv : ({y : Sphere d | ‖y.1 - z0.1‖ ≤ 2} : Set (Sphere d)) = Set.univ := by
      ext y; simp only [mem_ofPred_eq, mem_univ, iff_true]
      calc ‖y.1 - z0.1‖ ≤ ‖y.1‖ + ‖z0.1‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_sphere_val y, norm_sphere_val z0]; norm_num
    have hl := hL1 hN2 hx z0 (r := 2) (by norm_num)
    rwa [huniv, Measure.restrict_univ] at hl
  obtain ⟨hψt_cont, hψt_eq, hψt_bd⟩ := refined_tail_piece hd hN2 hc0_pos hCfar_pos hCL1_pos hMθ_ge1
    hθ_bd z0 ha_pos hc0_lt_RM hB hGfM_cd hGfM_eq hGfM_bd hL1_whole hF_int
  let ψt : E d → ℝ := {u : E d | R M / 2 < ‖u - z0.1‖}.indicator
    (fun u => (1 - radialCut z0.1 (R M) (2 * R M) u) * G_far d φ u)
  -- Combine via telescoping
  let F : Sphere d → ℝ := fun y => U_full d N x y.1 - (N : ℝ)
  have hint_cont : ∀ {g : E d → ℝ}, Continuous g → Integrable (fun y : Sphere d => F y * g y.1) (σ d) := by
    intro g hg
    obtain ⟨yM, _, hyM⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere d))).exists_isMaxOn
      ⟨e0 d, mem_univ _⟩ (hg.comp continuous_subtype_val).abs.continuousOn
    refine (hF_int.norm.mul_const |g yM.1|).mono'
      (hF_int.aestronglyMeasurable.mul (hg.comp continuous_subtype_val).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hyM (mem_univ y)) (norm_nonneg _))
  have hsplit_pt : ∀ y : Sphere d,
      F y * G_op d φ y = F y * ψ0 y.1 + (∑ m ∈ Finset.range M, F y * ψ_ann m y.1) + F y * ψt y.1 := fun y => by
    rw [show ψ0 y.1 = radialCut z0.1 (4 * a) (8 * a) y.1 * G_op d φ y from hψ0_eq y,
      show ψt y.1 = (1 - radialCut z0.1 (R M) (2 * R M) y.1) * G_op d φ y from hψt_eq y]
    have hsum_ann : ∑ m ∈ Finset.range M, F y * ψ_ann m y.1 =
        F y * ((radialCut z0.1 (R M) (2 * R M) y.1 - radialCut z0.1 (R 0) (2 * R 0) y.1) * G_op d φ y) := by
      have heach : ∀ m ∈ Finset.range M, F y * ψ_ann m y.1 = (F y * G_op d φ y) *
          (radialCut z0.1 (R (m + 1)) (2 * R (m + 1)) y.1 - radialCut z0.1 (R m) (2 * R m) y.1) :=
        fun m hm => by rw [(hann_props m hm).2.1 y]; ring
      rw [Finset.sum_congr rfl heach, ← Finset.mul_sum,
        Finset.sum_range_sub (fun m => radialCut z0.1 (R m) (2 * R m) y.1)]; ring
    have hR0 : R 0 = 4 * a := by simp [R]
    rw [hsum_ann, hR0, show 2 * (4 * a) = 8 * a by ring]; ring
  have hint0 : Integrable (fun y : Sphere d => F y * ψ0 y.1) (σ d) := hint_cont hψ0_cd.continuous
  have hint_ann : ∀ m ∈ Finset.range M, Integrable (fun y : Sphere d => F y * ψ_ann m y.1) (σ d) :=
    fun m hm => hint_cont (hann_props m hm).1.continuous
  have hint_t : Integrable (fun y : Sphere d => F y * ψt y.1) (σ d) := hint_cont hψt_cont
  have hsplit_int : ∫ y : Sphere d, F y * G_op d φ y ∂(σ d) =
      (∫ y : Sphere d, F y * ψ0 y.1 ∂(σ d)) +
      (∑ m ∈ Finset.range M, ∫ y : Sphere d, F y * ψ_ann m y.1 ∂(σ d)) +
      (∫ y : Sphere d, F y * ψt y.1 ∂(σ d)) := by
    simp_rw [hsplit_pt]
    have hint_s : Integrable (fun y : Sphere d => ∑ m ∈ Finset.range M, F y * ψ_ann m y.1) (σ d) :=
      integrable_finsetSum _ hint_ann
    have hint01 : Integrable (fun y : Sphere d => F y * ψ0 y.1 + ∑ m ∈ Finset.range M, F y * ψ_ann m y.1) (σ d) :=
      hint0.add hint_s
    rw [integral_add hint01 hint_t, integral_add hint0 hint_s, integral_finsetSum _ hint_ann]
  have hgeom : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m ≤ 2 :=
    (geom_sum_le_inv (by norm_num) (by norm_num) M).trans (by norm_num)
  have hann_sum : |∑ m ∈ Finset.range M, ∫ y : Sphere d, F y * ψ_ann m y.1 ∂(σ d)| ≤
      C_ann_tot * B * (a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80) := by
    have hnn_f : 0 ≤ (C_ann_tot / 4) * B * (a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg ha_pos.le hh_pos.le) _)
    calc |∑ m ∈ Finset.range M, ∫ y : Sphere d, F y * ψ_ann m y.1 ∂(σ d)|
        ≤ ∑ m ∈ Finset.range M, |∫ y : Sphere d, F y * ψ_ann m y.1 ∂(σ d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range M,
            ((C_ann_tot / 4) * B * (a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80) * (1 / 2 : ℝ) ^ m) :=
          Finset.sum_le_sum fun m hm => (hann_props m hm).2.2
      _ = ((C_ann_tot / 4) * B * (a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80)) *
            ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ ((C_ann_tot / 4) * B * (a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80)) * 2 :=
          mul_le_mul_of_nonneg_left hgeom hnn_f
      _ ≤ C_ann_tot * B * (a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80) := by linarith
  change |∫ y : Sphere d, F y * G_op d φ y ∂(σ d)| ≤ _
  rw [hsplit_int]
  have htri1 := abs_add_le ((∫ y : Sphere d, F y * ψ0 y.1 ∂(σ d)) +
      ∑ m ∈ Finset.range M, ∫ y : Sphere d, F y * ψ_ann m y.1 ∂(σ d))
    (∫ y : Sphere d, F y * ψt y.1 ∂(σ d))
  have htri2 := abs_add_le (∫ y : Sphere d, F y * ψ0 y.1 ∂(σ d))
    (∑ m ∈ Finset.range M, ∫ y : Sphere d, F y * ψ_ann m y.1 ∂(σ d))
  have hnn1 : 0 ≤ B * (a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80) :=
    mul_nonneg hB (Real.rpow_nonneg (div_nonneg ha_pos.le hh_pos.le) _)
  have hnn2 : 0 ≤ B * (a * (a / hScale d N) ^ (d - 1)) :=
    mul_nonneg hB (mul_nonneg ha_pos.le (pow_nonneg (div_nonneg ha_pos.le hh_pos.le) _))
  have hm1 := mul_le_mul_of_nonneg_right (show C_near_tot + C_ann_tot ≤ C_ref by dsimp [C_ref]; linarith) hnn1
  have hm2 := mul_le_mul_of_nonneg_right (show C_tail_tot ≤ C_ref by
    have : 0 ≤ C_near_tot := by dsimp [C_near_tot]; positivity
    have : 0 ≤ C_ann_tot := by dsimp [C_ann_tot]; positivity
    dsimp [C_ref]; linarith) hnn2
  have hψ0_bd' : |∫ y : Sphere d, F y * ψ0 y.1 ∂(σ d)| ≤
      C_near_tot * B * (a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80) := hψ0_bd
  have hψt_bd' : |∫ y : Sphere d, F y * ψt y.1 ∂(σ d)| ≤
      C_tail_tot * B * (a * (a / hScale d N) ^ (d - 1)) := hψt_bd
  linarith [htri1, htri2, hψ0_bd', hann_sum, hψt_bd', hm1, hm2,
    show C_ref * (B * (a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80)) +
        C_ref * (B * (a * (a / hScale d N) ^ (d - 1))) =
      C_ref * B * ((a / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80) + a * (a / hScale d N) ^ (d - 1)) by ring]

/-! ### Section 3: Spherical Shell Volume and Lattice Covering Count -/

private lemma capA_sub_le {d : ℕ} (hd : 2 ≤ d) {r1 r2 : ℝ}
    (hr1 : 0 ≤ r1) (hr12 : r1 ≤ r2) (hr2 : r2 ≤ 2) :
    capA d r2 - capA d r1 ≤ (r2 - r1) * r2 ^ (d - 1) := by
  have hcont := capA_integrand_continuousOn hd
  have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))
      volume 0 r1 :=
    (hcont.mono (by rw [uIcc_of_le hr1]; exact fun t ht => ⟨ht.1, ht.2.trans (hr12.trans hr2)⟩)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))
      volume r1 r2 :=
    (hcont.mono (by rw [uIcc_of_le hr12]; exact fun t ht => ⟨hr1.trans ht.1, ht.2.trans hr2⟩)).intervalIntegrable
  have hsub : capA d r2 - capA d r1 =
      ∫ t in r1..r2, t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) := by
    unfold capA; linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  rw [hsub]
  have hle : ∫ t in r1..r2, t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤
      ∫ _ in r1..r2, r2 ^ (d - 1) := by
    refine intervalIntegral.integral_mono_on hr12 hint2 intervalIntegrable_const fun t ht => ?_
    have ht0 : 0 ≤ t := hr1.trans ht.1
    have ht2 : t ≤ 2 := ht.2.trans hr2
    have hfac : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 := by
      refine Real.rpow_le_one (by nlinarith) (by nlinarith [sq_nonneg t]) ?_
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    calc t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)
        ≤ t ^ (d - 1) * 1 := mul_le_mul_of_nonneg_left hfac (pow_nonneg ht0 _)
      _ = t ^ (d - 1) := mul_one _
      _ ≤ r2 ^ (d - 1) := pow_le_pow_left₀ ht0 ht.2 _
  exact hle.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])

private lemma sigma_shell_le {d : ℕ} (hd : 2 ≤ d) (z : Sphere d) {r1 r2 : ℝ}
    (hr1 : 0 ≤ r1) (hr12 : r1 ≤ r2) (hr2 : r2 ≤ 2) :
    (σ d).real {y : Sphere d | r1 ≤ ‖y.1 - z.1‖ ∧ ‖y.1 - z.1‖ ≤ r2} ≤
      (r2 - r1) * r2 ^ (d - 1) / capA d 2 := by
  let S_hi : Set (Sphere d) := {y : Sphere d | ‖y.1 - z.1‖ ≤ r2}
  let S_lo : Set (Sphere d) := {y : Sphere d | ‖y.1 - z.1‖ < r1}
  have hSlo_meas : MeasurableSet S_lo :=
    (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
  have hsub_lo : S_lo ⊆ S_hi := fun y hy => le_trans (le_of_lt hy) hr12
  have hsub_ann : {y : Sphere d | r1 ≤ ‖y.1 - z.1‖ ∧ ‖y.1 - z.1‖ ≤ r2} ⊆ S_hi \ S_lo :=
    fun y ⟨h1, h2⟩ => ⟨h2, not_lt.mpr h1⟩
  have hmeas_le : (σ d).real {y : Sphere d | r1 ≤ ‖y.1 - z.1‖ ∧ ‖y.1 - z.1‖ ≤ r2} ≤
      (σ d).real S_hi - (σ d).real S_lo := by
    have h1 : (σ d) {y : Sphere d | r1 ≤ ‖y.1 - z.1‖ ∧ ‖y.1 - z.1‖ ≤ r2} ≤ (σ d) S_hi - (σ d) S_lo := by
      rw [← measure_sdiff hsub_lo hSlo_meas.nullMeasurableSet (measure_ne_top (σ d) _)]
      exact measure_mono hsub_ann
    have h2 := ENNReal.toReal_mono (ENNReal.sub_ne_top (measure_ne_top (σ d) _)) h1
    rwa [ENNReal.toReal_sub_of_le (measure_mono hsub_lo) (measure_ne_top (σ d) _)] at h2
  rw [σ_closedCap hd z (hr1.trans hr12) hr2, σ_openCap hd z hr1 (hr12.trans hr2), ← sub_div] at hmeas_le
  exact hmeas_le.trans (div_le_div_of_nonneg_right (capA_sub_le hd hr1 hr12 hr2) (capA_two_pos hd).le)

private lemma shell_lattice_card_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_shell : ℝ, 0 < C_shell ∧
      ∀ (z : Sphere d) {r a : ℝ}, 0 < a → 16 * a ≤ r → r ≤ Real.sqrt 2 →
        ∀ (S : Finset (Fin (d + 1) → ℤ)),
          (∀ p ∈ S, ∃ y : Sphere d,
            ‖y.1 - ((a / 2) / ((d + 1 : ℕ) : ℝ)) • latticePt (d + 1) p‖ ≤ a / 2 ∧
            |‖y.1 - z.1‖ - r| ≤ 2 * a) →
          (S.card : ℝ) ≤ C_shell * (r / a) ^ (d - 1) := by
  have hcap_pos : 0 < capA d 2 := capA_two_pos hd
  let K : ℝ := ((d + 1 : ℕ) : ℝ) * (8 * (2 : ℝ) ^ (d - 1) / capA d 2) * (2 : ℝ) ^ (d + 1)
  let C_shell : ℝ := K * (4 * ((d + 1 : ℕ) : ℝ)) ^ (d + 1)
  refine ⟨C_shell, by positivity, fun z {r a} ha h16a hr_sq2 S hS => ?_⟩
  let t : ℝ := (a / 2) / ((d + 1 : ℕ) : ℝ)
  have ht_pos : 0 < t := div_pos (half_pos ha) (by positivity)
  have ha_small : a ≤ 1 / 8 := by
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hr_hi : r + 4 * a ≤ 2 := by
    have : (5 / 4 : ℝ) * Real.sqrt 2 ≤ 2 := le_of_sq_le_sq
      (by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num) (by norm_num)
    linarith
  let ctr : (Fin (d + 1) → ℤ) → E d := fun p => t • latticePt (d + 1) p
  have hdisj : (S : Set (Fin (d + 1) → ℤ)).PairwiseDisjoint (fun p => Metric.ball (ctr p) (t / 2)) := by
    intro p _ q _ hpq; change Disjoint _ _; rw [Set.disjoint_left]
    intro u hup huq; rw [Metric.mem_ball] at hup huq
    obtain ⟨i, hi⟩ : ∃ i : Fin (d + 1), p i ≠ q i := by by_contra h; push Not at h; exact hpq (funext h)
    have h1 : (1 : ℝ) ≤ |(p i : ℝ) - (q i : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
    have hdist_ge : t ≤ ‖ctr p - ctr q‖ := by
      have hc := PiLp.norm_apply_le (ctr p - ctr q) i
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, latticePt_apply, latticePt_apply,
        smul_eq_mul, smul_eq_mul, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos] at hc
      exact (mul_one t ▸ mul_le_mul_of_nonneg_left h1 ht_pos.le).trans hc
    have htri : dist (ctr p) (ctr q) < t := by
      have := (dist_triangle (ctr p) u (ctr q)).trans_lt (by rw [dist_comm (ctr p) u]; exact add_lt_add hup huq)
      linarith
    rw [dist_eq_norm] at htri; linarith
  let Ann : Set (Sphere d) := {w : Sphere d | r - 4 * a ≤ ‖w.1 - z.1‖ ∧ ‖w.1 - z.1‖ ≤ r + 4 * a}
  let Irad : Set (Ioi (0 : ℝ)) := {ρ : Ioi (0 : ℝ) | 1 - a ≤ ρ.1 ∧ ρ.1 ≤ 1 + a}
  let Sector : Set (E d) := {u : E d | u ≠ 0 ∧ 1 - a ≤ ‖u‖ ∧ ‖u‖ ≤ 1 + a ∧
    r - 4 * a ≤ ‖‖u‖⁻¹ • u - z.1‖ ∧ ‖‖u‖⁻¹ • u - z.1‖ ≤ r + 4 * a}
  have hsub_sec : (⋃ p ∈ S, Metric.ball (ctr p) (t / 2)) ⊆ Sector := by
    intro u hu; simp only [mem_iUnion, Metric.mem_ball, dist_eq_norm] at hu
    obtain ⟨p, hpS, hup⟩ := hu; obtain ⟨y, hyc, hyz⟩ := hS p hpS
    have ht_le : t / 2 ≤ a / 2 := by
      have : t ≤ a / 2 := div_le_self (half_pos ha).le (by exact_mod_cast (show 1 ≤ d + 1 by omega))
      linarith
    have huy : ‖u - y.1‖ ≤ a := by
      have := norm_add_le (u - ctr p) (ctr p - y.1)
      rw [sub_add_sub_cancel, norm_sub_rev (ctr p) y.1] at this; linarith
    have hu_nd : |‖u‖ - 1| ≤ a := by rw [← norm_sphere_val y]; exact (abs_norm_sub_norm_le u y.1).trans huy
    rw [abs_le] at hu_nd
    have hu_pos : 0 < ‖u‖ := by linarith
    have hu_hat_diff : ‖‖u‖⁻¹ • u - u‖ ≤ a := by
      have h1 : |‖u‖⁻¹ - 1| * ‖u‖ = |‖u‖ - 1| := by
        calc |‖u‖⁻¹ - 1| * ‖u‖ = |‖u‖⁻¹ - 1| * |‖u‖| := by rw [abs_of_pos hu_pos]
          _ = |(‖u‖⁻¹ - 1) * ‖u‖| := (abs_mul _ _).symm
          _ = |‖u‖ - 1| := by rw [sub_mul, inv_mul_cancel₀ hu_pos.ne', one_mul, abs_sub_comm]
      rw [show ‖u‖⁻¹ • u - u = (‖u‖⁻¹ - 1) • u by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, h1]
      exact abs_le.mpr hu_nd
    have hu_hat_y : ‖‖u‖⁻¹ • u - y.1‖ ≤ 2 * a := by
      have := norm_add_le (‖u‖⁻¹ • u - u) (u - y.1); rw [sub_add_sub_cancel] at this; linarith
    have hdd : |‖‖u‖⁻¹ • u - z.1‖ - ‖y.1 - z.1‖| ≤ 2 * a := by
      have h1 := abs_norm_sub_norm_le (‖u‖⁻¹ • u - z.1) (y.1 - z.1)
      rw [sub_sub_sub_cancel_right] at h1; exact h1.trans hu_hat_y
    rw [abs_le] at hdd hyz
    exact ⟨norm_ne_zero_iff.mp hu_pos.ne', by linarith, by linarith, by linarith, by linarith⟩
  let B1 := volume (Metric.ball (0 : E d) 1)
  have hvol_sec : volume Sector ≤ ENNReal.ofReal (K * a ^ 2 * r ^ (d - 1)) * B1 := by
    have hmp := (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
    let S0 : Set ({(0 : E d)}ᶜ : Set (E d)) := Subtype.val ⁻¹' Sector
    have hpre : homeomorphUnitSphereProd (E d) ⁻¹' (Ann ×ˢ Irad) = S0 := by
      ext x
      simp only [mem_preimage, mem_prod, Ann, Irad, S0, Sector, mem_ofPred_eq,
        homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨x.2, h3, h4, h1, h2⟩,
             fun ⟨_, h3, h4, h1, h2⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
    have hAnn_m : MeasurableSet Ann :=
      (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).measurableSet.inter
        (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
    have hIrad_m : MeasurableSet Irad :=
      (isClosed_le continuous_const continuous_subtype_val).measurableSet.inter
        (isClosed_le continuous_subtype_val continuous_const).measurableSet
    have hSec_eq : volume Sector = (volume.comap Subtype.val) S0 := by
      have himg : Subtype.val '' S0 = Sector := by
        ext u; simp only [mem_image, S0, mem_preimage, Subtype.exists, mem_compl_iff, mem_singleton_iff]
        exact ⟨fun ⟨_, _, hv, hvu⟩ => hvu ▸ hv, fun hu => ⟨u, hu.1, hu, rfl⟩⟩
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E d)).compl).measurableSet_image.mpr hs)
        volume (by rw [← hpre]; exact (homeomorphUnitSphereProd (E d)).continuous.measurable (hAnn_m.prod hIrad_m)), himg]
    rw [hSec_eq, ← hpre, hmp.measure_preimage_emb (Homeomorph.measurableEmbedding _) (Ann ×ˢ Irad),
      Measure.prod_prod, show Module.finrank ℝ (E d) - 1 = d by rw [finrank_euclideanSpace_fin]; omega]
    have htoSph_eq : (volume : Measure (E d)).toSphere Ann =
        ENNReal.ofReal ((d + 1 : ℕ) : ℝ) * B1 * (σ d) Ann := by
      have hu : (volume : Measure (E d)).toSphere Set.univ = ENNReal.ofReal ((d + 1 : ℕ) : ℝ) * B1 := by
        rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, ENNReal.ofReal_natCast]
      rw [← hu]; simp only [σ, smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (toSphere_univ_ne_zero d) (toSphere_univ_ne_top d), one_mul]
    have hσAnn_le : (σ d) Ann ≤ ENNReal.ofReal ((8 * (2 : ℝ) ^ (d - 1) / capA d 2) * a * r ^ (d - 1)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (σ d) Ann)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := sigma_shell_le hd z (r1 := r - 4 * a) (r2 := r + 4 * a) (by linarith) (by linarith) hr_hi
      have hpow : (r + 4 * a) ^ (d - 1) ≤ (2 * r) ^ (d - 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 8 * a)) hcap_pos.le
      rw [show r + 4 * a - (r - 4 * a) = 8 * a by ring] at h1
      exact h1.trans (h2.trans_eq (by rw [mul_pow]; ring))
    have hIrad_le : Measure.volumeIoiPow d Irad ≤ ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * a) := by
      rw [Measure.volumeIoiPow, withDensity_apply _ hIrad_m]
      refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal ((2 : ℝ) ^ d)) hIrad_m fun ρ hρ =>
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_of_lt ρ.2) (by linarith [hρ.2]) d)).trans ?_
      rw [setLIntegral_const]
      have hIrad_vol : (volume.comap Subtype.val) Irad = volume (Icc (1 - a) (1 + a)) := by
        have himg : Subtype.val '' Irad = Icc (1 - a) (1 + a) := by
          ext s; simp only [mem_image, Irad, mem_ofPred_eq, Subtype.exists, mem_Ioi, mem_Icc]
          exact ⟨fun ⟨_, _, ht, hts⟩ => hts ▸ ht, fun hs => ⟨s, by linarith [hs.1], hs, rfl⟩⟩
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun s hs => (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr hs)
          volume hIrad_m, himg]
      rw [hIrad_vol, Real.volume_Icc, show (1 + a) - (1 - a) = 2 * a by ring,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [pow_succ]; ring))
    rw [htoSph_eq]
    calc ENNReal.ofReal ((d + 1 : ℕ) : ℝ) * B1 * (σ d) Ann * Measure.volumeIoiPow d Irad
        = (ENNReal.ofReal ((d + 1 : ℕ) : ℝ) * (σ d) Ann * Measure.volumeIoiPow d Irad) * B1 := by ring
      _ ≤ (ENNReal.ofReal ((d + 1 : ℕ) : ℝ) *
            ENNReal.ofReal ((8 * (2 : ℝ) ^ (d - 1) / capA d 2) * a * r ^ (d - 1)) *
            ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * a)) * B1 := by gcongr
      _ = ENNReal.ofReal (K * a ^ 2 * r ^ (d - 1)) * B1 := by
          have hr0 : 0 ≤ r := by linarith
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp [K]; ring
  have hvol_union : (S.card : ℝ≥0∞) * ENNReal.ofReal ((t / 2) ^ (d + 1)) * B1 ≤ volume Sector := by
    have h1 : ∑ p ∈ S, volume (Metric.ball (ctr p) (t / 2)) ≤ volume Sector := by
      rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]; exact measure_mono hsub_sec
    have hball : ∀ p : Fin (d + 1) → ℤ,
        volume (Metric.ball (ctr p) (t / 2)) = ENNReal.ofReal ((t / 2) ^ (d + 1)) * B1 := fun p => by
      rw [Measure.addHaar_ball volume (ctr p) (by positivity : 0 ≤ t / 2), finrank_euclideanSpace_fin]
    simp_rw [hball] at h1; rwa [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h1
  have hcancel := (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume (0 : E d) zero_lt_one).ne'
    measure_ball_lt_top.ne).mp (hvol_union.trans hvol_sec)
  have hreal : (S.card : ℝ) * (t / 2) ^ (d + 1) ≤ K * a ^ 2 * r ^ (d - 1) := by
    have hK_nn : 0 ≤ K := by dsimp [K]; positivity
    have hr0 : 0 ≤ r := by linarith
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcancel
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
  have hdiv : (S.card : ℝ) ≤ (K * a ^ 2 * r ^ (d - 1)) / (a / (4 * ((d + 1 : ℕ) : ℝ))) ^ (d + 1) := by
    rw [show t / 2 = a / (4 * ((d + 1 : ℕ) : ℝ)) by dsimp [t]; ring] at hreal
    exact (le_div_iff₀ (by positivity : 0 < (a / (4 * ((d + 1 : ℕ) : ℝ))) ^ (d + 1))).mpr hreal
  refine hdiv.trans_eq ?_
  rw [div_pow, div_pow, show a ^ (d + 1) = a ^ 2 * a ^ (d - 1) by
    rw [← pow_add, show 2 + (d - 1) = d + 1 by omega]]
  have hne1 : a ^ 2 ≠ 0 := by positivity
  have hne2 : a ^ (d - 1) ≠ 0 := by positivity
  have hne3 : (4 * ((d + 1 : ℕ) : ℝ)) ^ (d + 1) ≠ 0 := by positivity
  dsimp [C_shell]; field_simp [hne1, hne2, hne3]

/-! ### Section 4: Spherical Cap Endpoint Theorem on `Sphere d` -/

private def capDisc {d N : ℕ} (x : Fin N → Sphere d) (f : E d → ℝ) : ℝ :=
  (∑ j : Fin N, f (x j).1) - (N : ℝ) * ∫ y : Sphere d, f y.1 ∂(σ d)

private lemma capDisc_pou_sum {d N : ℕ} (P : PouData (d + 1)) {x : Fin N → Sphere d}
    {t : ℝ} (G : Finset (Fin (d + 1) → ℤ))
    (hG_sum : ∀ y ∈ Metric.closedBall (0 : E d) 2,
      ∑ p ∈ G, P.φ (t⁻¹ • (y - t • WithLp.toLp 2 (fun i => (p i : ℝ)))) = 1)
    {f : E d → ℝ} (hf : Continuous f) :
    capDisc x f = ∑ p ∈ G, capDisc x (fun u => P.φ (t⁻¹ • (u - t • latticePt (d + 1) p)) * f u) := by
  let bump : (Fin (d + 1) → ℤ) → E d → ℝ := fun p u => P.φ (t⁻¹ • (u - t • latticePt (d + 1) p))
  have hsum_sph : ∀ y : Sphere d, f y.1 = ∑ p ∈ G, bump p y.1 * f y.1 := fun y => by
    have hy : y.1 ∈ Metric.closedBall (0 : E d) 2 := by simp [Metric.mem_closedBall, norm_sphere_val y]
    rw [← Finset.sum_mul]; have h1 : ∑ p ∈ G, bump p y.1 = 1 := hG_sum y.1 hy; rw [h1, one_mul]
  have hint : ∀ p ∈ G, Integrable (fun y : Sphere d => bump p y.1 * f y.1) (σ d) := fun p _ => by
    have hc : Continuous (bump p) := P.hs.continuous.comp ((continuous_id.sub continuous_const).const_smul t⁻¹)
    exact ((hc.mul hf).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  dsimp [capDisc]
  have h1 : ∑ j : Fin N, f (x j).1 = ∑ p ∈ G, ∑ j : Fin N, bump p (x j).1 * f (x j).1 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => hsum_sph (x j)
  have h2 : ∫ y : Sphere d, f y.1 ∂(σ d) = ∑ p ∈ G, ∫ y : Sphere d, bump p y.1 * f y.1 ∂(σ d) := by
    rw [← integral_finsetSum G hint]; exact integral_congr_ae (Eventually.of_forall hsum_sph)
  rw [h1, h2, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma env_top_core_bound {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) (P : PouData (d + 1))
    {c0 C_12 M_θ r aJ : ℝ} (hc0_pos : 0 < c0) (hc0_le : c0 ≤ 1 / 16)
    (hC12_pos : 0 < C_12) (hMθ : 1 ≤ M_θ)
    {x : Fin N → Sphere d} (z : Sphere d)
    (hC12 : ∀ (z0 : Sphere d) {r' B : ℝ}, 0 < r' → r' ≤ 1 / 4 → 0 ≤ B →
      ∀ {φ : E d → ℝ}, ContDiff ℝ 2 φ →
        (∀ ζ : Sphere d, r' < ‖ζ.1 - z0.1‖ → φ ζ.1 = 0) →
        (∀ u : E d, |φ u| ≤ B) →
        (∀ u : E d, ‖fderiv ℝ φ u‖ ≤ B * r'⁻¹) →
        (∀ u : E d, ‖iteratedFDeriv ℝ 2 φ u‖ ≤ B * r' ^ (-2 : ℝ)) →
        |capDisc x φ| ≤ C_12 * B * (1 + r' / hScale d N) ^ (d - 1))
    (h64h : 64 * hScale d N < r) (haJ_pos : 0 < aJ)
    (haJ_le : aJ ≤ min (r / 8) (c0 / 32)) (haJ_gt : min (r / 8) (c0 / 32) / 2 < aJ)
    {f : E d → ℝ} (hf_s : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_supp : ∀ u, r + aJ ≤ ‖u - z.1‖ → f u = 0)
    (hf_bd : ∀ k ≤ 4, ∀ u : E d, ‖iteratedFDeriv ℝ k f u‖ ≤ (384 * M_θ) * aJ ^ (-(k : ℤ))) :
    let t_fix : ℝ := (1 / 8 : ℝ) / ((d + 1 : ℕ) : ℝ)
    let C_top_a : ℝ := C_12 * (1024 * (384 * M_θ)) * (3 : ℝ) ^ (d - 1)
    let C_top_B : ℝ := 4 * (4 * P.C * ((d + 1 : ℕ) : ℝ) ^ 4) * ((384 * M_θ) * (16 / c0) ^ 2)
    let C_top_b : ℝ := (2 * (2 / t_fix + 3)) ^ (d + 1) * (C_12 * C_top_B * (1 + 1 / c0) ^ (d - 1))
    |capDisc x f| ≤ max C_top_a C_top_b * (r / hScale d N) ^ (d - 1) := by
  intro t_fix C_top_a C_top_B C_top_b
  let h := hScale d N
  have hh_pos : 0 < h := hScale_pos (by omega)
  have hr_pos : 0 < r := by linarith
  have hP0 : 0 ≤ P.C := by linarith [P.hC]
  have hC12' : ∀ (z0 : Sphere d) {r' B : ℝ}, 0 < r' → r' ≤ 1 / 4 → 0 ≤ B →
      ∀ {φ : E d → ℝ}, ContDiff ℝ 2 φ → (∀ ζ : Sphere d, r' < ‖ζ.1 - z0.1‖ → φ ζ.1 = 0) →
        (∀ k ≤ 2, ∀ u : E d, ‖iteratedFDeriv ℝ k φ u‖ ≤ B * r' ^ (-(k : ℤ))) →
        |capDisc x φ| ≤ C_12 * B * (1 + r' / h) ^ (d - 1) := fun z0 {r' B} hr' hr'4 hB {φ} hφ hsp hbd =>
    hC12 z0 hr' hr'4 hB hφ hsp
      (fun u => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbd 0 (by omega) u)
      (fun u => by simpa [norm_iteratedFDeriv_one, zpow_neg_one] using hbd 1 (by omega) u)
      (fun u => by
        have h2 := hbd 2 (by omega) u
        have heq : r' ^ (-((2 : ℕ) : ℤ)) = r' ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr'.le,
            Real.rpow_natCast, zpow_neg, zpow_natCast]
        rwa [heq] at h2)
  by_cases hr_small : r ≤ c0 / 4
  · have haJ_ge : r / 16 < aJ := by rw [min_eq_left (by linarith)] at haJ_gt; linarith
    have haJ_r8 : aJ ≤ r / 8 := haJ_le.trans (min_le_left _ _)
    have hrtop_pos : 0 < r + aJ := by linarith
    have hc := hC12' z (r' := r + aJ) (B := 1024 * (384 * M_θ)) hrtop_pos (by linarith) (by positivity)
      (hf_s.of_le (by simp)) (fun ζ hζ => hf_supp ζ.1 hζ.le) (fun k hk u => by
        have hsc := zpow_neg_scale_le haJ_pos hrtop_pos (by norm_num : (1 : ℝ) ≤ 32) (by linarith) hk
        exact (hf_bd k (by omega) u).trans ((mul_le_mul_of_nonneg_left hsc (by positivity)).trans_eq (by ring)))
    have h1rh : 1 + (r + aJ) / h ≤ 3 * (r / h) := by
      have h1 : (1 : ℝ) ≤ r / h := (one_le_div hh_pos).mpr (by linarith)
      have h2 : (r + aJ) / h ≤ 2 * (r / h) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hh_pos.le
      linarith
    have hpow : (1 + (r + aJ) / h) ^ (d - 1) ≤ (3 : ℝ) ^ (d - 1) * (r / h) ^ (d - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1rh (d - 1)
    exact hc.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans
      ((le_of_eq (by dsimp [C_top_a, h]; ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (div_nonneg hr_pos.le hh_pos.le) _))))
  · have hr_gt : c0 / 4 < r := lt_of_not_ge hr_small
    have haJ_ge : c0 / 64 < aJ := by rw [min_eq_right (by linarith)] at haJ_gt; linarith
    obtain ⟨G, hG_card, hG_sum, _⟩ := P.hcover t_fix 2 0 (by dsimp [t_fix]; positivity) (by norm_num)
    let bump : (Fin (d + 1) → ℤ) → E d → ℝ := fun p u => P.φ (t_fix⁻¹ • (u - t_fix • latticePt (d + 1) p))
    have hbump_s : ∀ p, ContDiff ℝ 2 (bump p) := fun p =>
      (P.hs.of_le (by simp)).comp ((contDiff_id.sub contDiff_const).const_smul t_fix⁻¹)
    have hterm_bd : ∀ p ∈ G, |capDisc x (fun u => bump p u * f u)| ≤
        C_12 * C_top_B * (1 + 1 / c0) ^ (d - 1) * (r / h) ^ (d - 1) := fun p _ => by
      by_cases hex_z : ∃ zp : Sphere d, ‖zp.1 - t_fix • latticePt (d + 1) p‖ ≤ 1 / 8
      · obtain ⟨zp, hzp⟩ := hex_z
        have hsupp_p : ∀ ζ : Sphere d, 1 / 4 < ‖ζ.1 - zp.1‖ → bump p ζ.1 * f ζ.1 = 0 := fun ζ hζ => by
          have hgt : 1 / 8 < ‖ζ.1 - t_fix • latticePt (d + 1) p‖ := by
            have := norm_add_le (ζ.1 - t_fix • latticePt (d + 1) p) (t_fix • latticePt (d + 1) p - zp.1)
            rw [sub_add_sub_cancel, norm_sub_rev (t_fix • latticePt (d + 1) p) zp.1] at this; linarith
          dsimp only [bump, t_fix]
          rw [pou_bump_eq_zero_of_norm_gt (by omega) P.hsupp (by norm_num : (0 : ℝ) < 1 / 8) p hgt, zero_mul]
        have hbump_bd : ∀ k ≤ 2, ∀ u : E d,
            ‖iteratedFDeriv ℝ k (bump p) u‖ ≤ (4 * P.C * ((d + 1 : ℕ) : ℝ) ^ 4) * (1 / 4 : ℝ) ^ (-(k : ℤ)) :=
          fun k hk u => by
            have h1 := norm_iteratedFDeriv_pou_bump_le4 (by omega) P (by norm_num : (0 : ℝ) < 1 / 8) p (k := k) (by omega) u
            have hsc := zpow_neg_scale_le (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (0 : ℝ) < 1 / 4)
              (by norm_num : (1 : ℝ) ≤ 2) (by norm_num) hk
            exact h1.trans ((mul_le_mul_of_nonneg_left hsc (by positivity)).trans_eq (by ring))
        have henv_bd : ∀ k ≤ 2, ∀ u : E d,
            ‖iteratedFDeriv ℝ k f u‖ ≤ ((384 * M_θ) * (16 / c0) ^ 2) * (1 / 4 : ℝ) ^ (-(k : ℤ)) :=
          fun k hk u => by
            have hle_14 : (1 / 4 : ℝ) ≤ (16 / c0) * aJ := by
              have : (16 / c0) * (c0 / 64) = 1 / 4 := by field_simp [hc0_pos.ne']; norm_num
              linarith [mul_le_mul_of_nonneg_left haJ_ge.le (by positivity : 0 ≤ 16 / c0)]
            have hsc := zpow_neg_scale_le haJ_pos (by norm_num : (0 : ℝ) < 1 / 4)
              ((one_le_div hc0_pos).mpr (by linarith)) hle_14 hk
            exact (hf_bd k (by omega) u).trans ((mul_le_mul_of_nonneg_left hsc (by positivity)).trans_eq (by ring))
        have hc := hC12' zp (r' := 1 / 4) (B := C_top_B) (by norm_num) le_rfl (by positivity)
          ((hbump_s p).mul (hf_s.of_le (by simp))) hsupp_p (fun k hk u => by
            simpa only [C_top_B] using norm_iteratedFDeriv_mul_scale_le (hbump_s p) (hf_s.of_le (by simp))
              (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 1 / 4) hbump_bd henv_bd hk u)
        have h14_le : 1 + (1 / 4 : ℝ) / h ≤ (1 + 1 / c0) * (r / h) := by
          have h1 : (1 : ℝ) ≤ r / h := (one_le_div hh_pos).mpr (by linarith)
          have h2 : (1 / 4 : ℝ) / h ≤ (1 / c0) * (r / h) := by
            rw [div_mul_div_comm, one_mul, div_le_div_iff₀ hh_pos (mul_pos hc0_pos hh_pos)]; nlinarith
          linarith
        have hpow : (1 + (1 / 4 : ℝ) / h) ^ (d - 1) ≤ (1 + 1 / c0) ^ (d - 1) * (r / h) ^ (d - 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h14_le (d - 1)
        exact hc.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring))
      · push Not at hex_z
        have hzero : ∀ y : Sphere d, bump p y.1 * f y.1 = 0 := fun y => by
          dsimp only [bump, t_fix]
          rw [pou_bump_eq_zero_of_norm_gt (by omega) P.hsupp (by norm_num : (0 : ℝ) < 1 / 8) p (hex_z y), zero_mul]
        have hd0 : capDisc x (fun u => bump p u * f u) = 0 := by
          dsimp [capDisc]; simp only [hzero, Finset.sum_const_zero, integral_zero, mul_zero, sub_zero]
        rw [hd0, abs_zero]; positivity
    rw [capDisc_pou_sum P G hG_sum hf_s.continuous]
    have hsum := ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum hterm_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))).trans
      (mul_le_mul_of_nonneg_right hG_card (by positivity))
    exact hsum.trans ((le_of_eq (by dsimp [C_top_b, h]; ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (div_nonneg hr_pos.le hh_pos.le) _)))

private lemma env_dyadic_layer_bound {d N j : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) (P : PouData (d + 1))
    {c0 C_ref C_shell M_θ r : ℝ}
    (hCref_pos : 0 < C_ref) (hMθ : 1 ≤ M_θ)
    (hshell : ∀ (z : Sphere d) {r' a' : ℝ}, 0 < a' → 16 * a' ≤ r' → r' ≤ Real.sqrt 2 →
      ∀ (S : Finset (Fin (d + 1) → ℤ)),
        (∀ p ∈ S, ∃ y : Sphere d,
          ‖y.1 - ((a' / 2) / ((d + 1 : ℕ) : ℝ)) • latticePt (d + 1) p‖ ≤ a' / 2 ∧
          |‖y.1 - z.1‖ - r'| ≤ 2 * a') →
        (S.card : ℝ) ≤ C_shell * (r' / a') ^ (d - 1))
    {x : Fin N → Sphere d} (z : Sphere d)
    (href : ∀ (z0 : Sphere d) {a' B : ℝ}, hScale d N ≤ a' → a' ≤ c0 / 32 → 0 ≤ B →
      ∀ {φ : E d → ℝ}, ContDiff ℝ 4 φ →
        (∀ ζ : Sphere d, a' < ‖ζ.1 - z0.1‖ → φ ζ.1 = 0) →
        (∀ k ≤ 4, ∀ u : E d, ‖iteratedFDeriv ℝ k φ u‖ ≤ B * a' ^ (-(k : ℤ))) →
        |capDisc x φ| ≤ C_ref * B *
          ((a' / hScale d N) ^ (((d : ℝ) - 1) - 1 / 80) + a' * (a' / hScale d N) ^ (d - 1)))
    (hr_sq2 : r ≤ Real.sqrt 2)
    (h16a : 16 * ((2 : ℝ) ^ j * hScale d N) ≤ r) (hac0 : (2 : ℝ) ^ j * hScale d N ≤ c0 / 32)
    {δ : E d → ℝ} (hδ_cd : ContDiff ℝ 4 δ)
    (hδ_supp : ∀ u : E d, 2 * ((2 : ℝ) ^ j * hScale d N) < |‖u - z.1‖ - r| → δ u = 0)
    (hδ_bd : ∀ k ≤ 4, ∀ u : E d,
      ‖iteratedFDeriv ℝ k δ u‖ ≤ (2 * (384 * M_θ)) * ((2 : ℝ) ^ j * hScale d N) ^ (-(k : ℤ))) :
    let a := (2 : ℝ) ^ j * hScale d N
    let C_prod4 := 16 * (16 * P.C * ((d + 1 : ℕ) : ℝ) ^ 4) * (2 * (384 * M_θ))
    |capDisc x δ| ≤
      C_shell * (C_ref * C_prod4) * (((2 : ℝ) ^ (-(1 : ℝ) / 80)) ^ j + a) * (r / hScale d N) ^ (d - 1) := by
  classical
  intro a C_prod4
  let h := hScale d N
  let Et : ℝ := (a / h) ^ (((d : ℝ) - 1) - 1 / 80) + a * (a / h) ^ (d - 1)
  have hh_pos : 0 < h := hScale_pos (by omega)
  have hap : 0 < a := by dsimp [a]; positivity
  have hP0 : 0 ≤ P.C := by linarith [P.hC]
  have ha_h : h ≤ a := by dsimp [a, h]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
  let t_j : ℝ := (a / 2) / ((d + 1 : ℕ) : ℝ)
  obtain ⟨G, _, hG_sum, _⟩ := P.hcover t_j 2 0 (by dsimp [t_j]; positivity) (by norm_num)
  let bump : (Fin (d + 1) → ℤ) → E d → ℝ := fun p u => P.φ (t_j⁻¹ • (u - t_j • latticePt (d + 1) p))
  have hbump_cd : ∀ p, ContDiff ℝ 4 (bump p) := fun p =>
    (P.hs.of_le (by simp)).comp ((contDiff_id.sub contDiff_const).const_smul t_j⁻¹)
  let G_act := G.filter fun p =>
    ∃ y : Sphere d, ‖y.1 - t_j • latticePt (d + 1) p‖ ≤ a / 2 ∧ |‖y.1 - z.1‖ - r| ≤ 2 * a
  have hzero_out : ∀ p ∈ G, p ∉ G_act → capDisc x (fun u => bump p u * δ u) = 0 := fun p hp hp_not => by
    have hfn0 : ∀ y : Sphere d, bump p y.1 * δ y.1 = 0 := fun y => by
      by_contra hne
      have h1 : ‖y.1 - t_j • latticePt (d + 1) p‖ ≤ a / 2 := by
        by_contra hgt; push Not at hgt
        exact left_ne_zero_of_mul hne (pou_bump_eq_zero_of_norm_gt (by omega) P.hsupp (half_pos hap) p hgt)
      have h2 : |‖y.1 - z.1‖ - r| ≤ 2 * a := by
        by_contra hgt; push Not at hgt; exact right_ne_zero_of_mul hne (hδ_supp y.1 hgt)
      exact hp_not (Finset.mem_filter.mpr ⟨hp, ⟨y, h1, h2⟩⟩)
    dsimp [capDisc]; simp only [hfn0, Finset.sum_const_zero, integral_zero, mul_zero, sub_zero]
  have hact_bd : ∀ p ∈ G_act, |capDisc x (fun u => bump p u * δ u)| ≤ C_ref * C_prod4 * Et := fun p hp => by
    obtain ⟨zp, hzp_c, _⟩ := (Finset.mem_filter.mp hp).2
    have hsupp_p : ∀ ζ : Sphere d, a < ‖ζ.1 - zp.1‖ → bump p ζ.1 * δ ζ.1 = 0 := fun ζ hζ => by
      have hgt : a / 2 < ‖ζ.1 - t_j • latticePt (d + 1) p‖ := by
        have := norm_add_le (ζ.1 - t_j • latticePt (d + 1) p) (t_j • latticePt (d + 1) p - zp.1)
        rw [sub_add_sub_cancel, norm_sub_rev (t_j • latticePt (d + 1) p) zp.1] at this; linarith
      dsimp only [bump, t_j]
      rw [pou_bump_eq_zero_of_norm_gt (by omega) P.hsupp (half_pos hap) p hgt, zero_mul]
    have hbump_bd : ∀ k ≤ 4, ∀ u : E d,
        ‖iteratedFDeriv ℝ k (bump p) u‖ ≤ (16 * P.C * ((d + 1 : ℕ) : ℝ) ^ 4) * a ^ (-(k : ℤ)) :=
      fun k hk u => by
        have h1 := norm_iteratedFDeriv_pou_bump_le4 (by omega) P (half_pos hap) p hk u
        have hsc := zpow_neg_scale_le (half_pos hap) hap (by norm_num : (1 : ℝ) ≤ 2) (by linarith) hk
        exact h1.trans ((mul_le_mul_of_nonneg_left hsc (by positivity)).trans_eq (by ring))
    have hprod_bd : ∀ k ≤ 4, ∀ u : E d,
        ‖iteratedFDeriv ℝ k (fun y => bump p y * δ y) u‖ ≤ C_prod4 * a ^ (-(k : ℤ)) := fun k hk u => by
      have h1 := norm_iteratedFDeriv_mul_scale_le_m (hbump_cd p) hδ_cd
        (by positivity) (by positivity) hap hbump_bd hδ_bd hk u
      rw [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num] at h1; simpa only [C_prod4] using h1
    exact href zp ha_h hac0 (by positivity) ((hbump_cd p).mul hδ_cd) hsupp_p hprod_bd
  have hcard_act : (G_act.card : ℝ) ≤ C_shell * (r / a) ^ (d - 1) :=
    hshell z hap h16a hr_sq2 G_act (fun p hp => (Finset.mem_filter.mp hp).2)
  have halg : (r / a) ^ (d - 1) * Et = (((2 : ℝ) ^ (-(1 : ℝ) / 80)) ^ j + a) * (r / h) ^ (d - 1) := by
    have hrpow_split : (a / h) ^ (((d : ℝ) - 1) - 1 / 80) = (a / h) ^ (d - 1) * ((2 : ℝ) ^ (-(1 : ℝ) / 80)) ^ j := by
      rw [sub_eq_add_neg, Real.rpow_add (div_pos hap hh_pos),
        show (a / h) ^ ((d : ℝ) - 1) = (a / h) ^ (d - 1) by
          rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]]
      congr 1
      have hratio : a / h = (2 : ℝ) ^ j := by dsimp [a, h]; exact mul_div_cancel_right₀ _ hh_pos.ne'
      rw [hratio, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
        mul_comm (j : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]; congr 2; ring
    have hmp : (r / a) ^ (d - 1) * (a / h) ^ (d - 1) = (r / h) ^ (d - 1) := by
      rw [← mul_pow]; congr 1; field_simp [hap.ne', hh_pos.ne']
    dsimp [Et]; rw [hrpow_split]; linear_combination (((2 : ℝ) ^ (-(1 : ℝ) / 80)) ^ j + a) * hmp
  rw [capDisc_pou_sum P G hG_sum hδ_cd.continuous, ← Finset.sum_subset (Finset.filter_subset _ G) hzero_out]
  have hEt_nn : 0 ≤ Et := add_nonneg (Real.rpow_nonneg (div_nonneg hap.le hh_pos.le) _) (by positivity)
  have h1 := ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hact_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))).trans
    (mul_le_mul_of_nonneg_right hcard_act (by positivity))
  exact h1.trans_eq (by
    change _ = C_shell * (C_ref * C_prod4) * _ * (r / h) ^ (d - 1)
    linear_combination C_shell * (C_ref * C_prod4) * halg)

private lemma finest_shell_sandwich {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {M_θ : ℝ} (hMθ : 1 ≤ M_θ)
    (hθ_bd : ∀ k ≤ 4, ∀ t : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ M_θ)
    {x : Fin N → Sphere d} (z : Sphere d) {r B_env : ℝ} (closed : Bool)
    (h64h : 64 * hScale d N < r) (hr_sq2 : r ≤ Real.sqrt 2)
    (hup_bd : |capDisc x (radialCut z.1 r (r + hScale d N))| ≤ B_env * (r / hScale d N) ^ (d - 1))
    (hlo_bd : |capDisc x (radialCut z.1 (r - hScale d N) r)| ≤ B_env * (r / hScale d N) ^ (d - 1)) :
    let S_cap : Set (Sphere d) := {y : Sphere d | if closed then ‖y.1 - z.1‖ ≤ r else ‖y.1 - z.1‖ < r}
    |(∑ j : Fin N, S_cap.indicator (fun _ => (1 : ℝ)) (x j)) - (N : ℝ) * (capA d r / capA d 2)| ≤
      (B_env + (2 : ℝ) ^ (d - 1) / capA d 2) * (r / hScale d N) ^ (d - 1) := by
  intro S_cap
  let h := hScale d N
  let ind : Sphere d → ℝ := S_cap.indicator (fun _ => (1 : ℝ))
  have hh_pos : 0 < h := hScale_pos (by omega)
  have hr_pos : 0 < r := by linarith
  have hr_le2 : r ≤ 2 := hr_sq2.trans (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
  have hcap_pos : 0 < capA d 2 := capA_two_pos hd
  have hNh_eq : (N : ℝ) * h = (h ^ (d - 1))⁻¹ := by
    have h1 : (N : ℝ) = (h ^ d)⁻¹ := by rw [show h ^ d = (N : ℝ)⁻¹ from hScale_pow_d (by omega) (by omega), inv_inv]
    rw [h1, show h ^ d = h ^ (d - 1) * h by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
      mul_inv, mul_assoc, inv_mul_cancel₀ hh_pos.ne', mul_one]
  have hScap_meas : MeasurableSet S_cap := by
    cases closed
    · exact (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
    · exact (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
  have hexp_eq : (N : ℝ) * (capA d r / capA d 2) = (N : ℝ) * ∫ y : Sphere d, ind y ∂(σ d) := by
    have hsig : (σ d).real S_cap = capA d r / capA d 2 := by
      cases closed
      · exact σ_openCap hd z hr_pos.le hr_le2
      · exact σ_closedCap hd z hr_pos.le hr_le2
    rw [← hsig]; congr 1; exact (integral_indicator_one hScap_meas).symm
  have hind01 : ∀ (S : Set (Sphere d)) (y : Sphere d),
      0 ≤ S.indicator (fun _ => (1 : ℝ)) y ∧ S.indicator (fun _ => (1 : ℝ)) y ≤ 1 := fun S y => by
    by_cases hy : y ∈ S <;> simp [Set.indicator, hy]
  let χp := radialCut z.1 r (r + h)
  let χm := radialCut z.1 (r - h) r
  have hχp := radialCut_properties hMθ hθ_bd z.1 r (r + h) hr_pos (by linarith)
  have hχm := radialCut_properties hMθ hθ_bd z.1 (r - h) r (by linarith) (by linarith)
  have hχp_int : Integrable (fun y : Sphere d => χp y.1) (σ d) :=
    (hχp.1.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hχm_int : Integrable (fun y : Sphere d => χm y.1) (σ d) :=
    (hχm.1.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hScap_int : Integrable ind (σ d) := (integrable_const (1 : ℝ)).indicator hScap_meas
  have hmono_up : ∀ y : Sphere d, ind y ≤ χp y.1 := fun y => by
    dsimp only [ind, χp]; by_cases hy : y ∈ S_cap
    · have hle : ‖y.1 - z.1‖ ≤ r := by
        cases closed <;> (simp only [S_cap, mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte] at hy; linarith)
      rw [Set.indicator_of_mem hy, hχp.2.2.1 y.1 hle]
    · rw [Set.indicator_of_notMem hy]; exact (hχp.2.1 y.1).1
  have hmono_lo : ∀ y : Sphere d, χm y.1 ≤ ind y := fun y => by
    dsimp only [ind, χm]; by_cases hy : y ∈ S_cap
    · rw [Set.indicator_of_mem hy]; exact (hχm.2.1 y.1).2
    · rw [Set.indicator_of_notMem hy]
      have hge : r ≤ ‖y.1 - z.1‖ := by
        cases closed
        · exact le_of_not_gt (by simpa [S_cap] using hy)
        · exact le_of_lt (lt_of_not_ge (by simpa [S_cap] using hy))
      rw [hχm.2.2.2.1 y.1 hge]
  have hshell_diff : ∀ {f g : Sphere d → ℝ} {r1 r2 : ℝ}, Integrable f (σ d) → Integrable g (σ d) →
      0 ≤ r1 → r1 ≤ r2 → r2 ≤ 2 → r2 - r1 = h → r2 ≤ 2 * r →
      (∀ y : Sphere d, f y - g y ≤
        ({y : Sphere d | r1 ≤ ‖y.1 - z.1‖ ∧ ‖y.1 - z.1‖ ≤ r2} : Set (Sphere d)).indicator (fun _ => (1 : ℝ)) y) →
      (N : ℝ) * ((∫ y : Sphere d, f y ∂(σ d)) - ∫ y : Sphere d, g y ∂(σ d)) ≤
        ((2 : ℝ) ^ (d - 1) / capA d 2) * (r / h) ^ (d - 1) := by
    intro f g r1 r2 hf hg hr1 hr12 hr2 hdiff hr2r hpt
    let Sh : Set (Sphere d) := {y : Sphere d | r1 ≤ ‖y.1 - z.1‖ ∧ ‖y.1 - z.1‖ ≤ r2}
    have hSh_m : MeasurableSet Sh :=
      (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).measurableSet.inter
        (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
    have hint_le : (∫ y : Sphere d, f y ∂(σ d)) - ∫ y : Sphere d, g y ∂(σ d) ≤ (σ d).real Sh := by
      rw [← integral_sub hf hg, ← integral_indicator_one hSh_m]
      exact integral_mono (hf.sub hg) ((integrable_const 1).indicator hSh_m) hpt
    have hsig := ((sigma_shell_le hd z hr1 hr12 hr2).trans_eq (by rw [hdiff])).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr2r (d - 1)) hh_pos.le) hcap_pos.le)
    refine (mul_le_mul_of_nonneg_left (hint_le.trans hsig) (Nat.cast_nonneg N)).trans_eq ?_
    rw [mul_pow, show (N : ℝ) * (h * ((2 : ℝ) ^ (d - 1) * r ^ (d - 1)) / capA d 2) =
      ((N : ℝ) * h) * ((2 : ℝ) ^ (d - 1) * r ^ (d - 1)) / capA d 2 by ring, hNh_eq, div_pow]
    field_simp [hh_pos.ne', hcap_pos.ne']
  have hrh_le2 : r + h ≤ 2 := by
    have : (5 / 4 : ℝ) * Real.sqrt 2 ≤ 2 := le_of_sq_le_sq
      (by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num) (by norm_num)
    linarith
  have hsh_up := hshell_diff hχp_int hScap_int (r1 := r) (r2 := r + h)
    hr_pos.le (by linarith) hrh_le2 (by ring) (by linarith) fun y => by
    dsimp only [ind, χp]
    by_cases h1 : ‖y.1 - z.1‖ < r
    · rw [Set.indicator_of_mem (by cases closed <;> simp [S_cap, h1, h1.le]), hχp.2.2.1 y.1 h1.le, sub_self]
      exact (hind01 _ y).1
    · by_cases h2 : r + h ≤ ‖y.1 - z.1‖
      · rw [hχp.2.2.2.1 y.1 h2]; exact (show 0 - S_cap.indicator (fun _ => (1 : ℝ)) y ≤ 0 by linarith [(hind01 S_cap y).1]).trans (hind01 _ y).1
      · rw [Set.indicator_of_mem (show y ∈ {y : Sphere d | r ≤ ‖y.1 - z.1‖ ∧ ‖y.1 - z.1‖ ≤ r + h} from
          ⟨le_of_not_gt h1, le_of_not_ge h2⟩)]
        linarith [(hind01 S_cap y).1, (hχp.2.1 y.1).2]
  have hsh_lo := hshell_diff hScap_int hχm_int (r1 := r - h) (r2 := r)
    (by linarith) (by linarith) hr_le2 (by ring) (by linarith) fun y => by
    dsimp only [ind, χm]
    by_cases h1 : ‖y.1 - z.1‖ ≤ r - h
    · rw [hχm.2.2.1 y.1 h1]; exact (show S_cap.indicator (fun _ => (1 : ℝ)) y - 1 ≤ 0 by linarith [(hind01 S_cap y).2]).trans (hind01 _ y).1
    · by_cases h2 : r < ‖y.1 - z.1‖
      · rw [Set.indicator_of_notMem (by cases closed <;> simp [S_cap, not_le.mpr h2, not_lt.mpr h2.le]),
          hχm.2.2.2.1 y.1 h2.le, sub_self]; exact (hind01 _ y).1
      · rw [Set.indicator_of_mem (show y ∈ {y : Sphere d | r - h ≤ ‖y.1 - z.1‖ ∧ ‖y.1 - z.1‖ ≤ r} from
          ⟨le_of_lt (lt_of_not_ge h1), le_of_not_gt h2⟩)]
        linarith [(hind01 S_cap y).2, (hχm.2.1 y.1).1]
  rw [hexp_eq, abs_le]
  have hsum_up := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hmono_up (x j)
  have hsum_lo := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hmono_lo (x j)
  have hdp := (abs_le.mp hup_bd).2; have hdm := (abs_le.mp hlo_bd).1
  dsimp [capDisc] at hdp hdm; constructor <;> linarith

/-- Main spherical cap endpoint discrepancy theorem on `Sphere d` under Eq. (21). -/
theorem sphere_cap_endpoint_of_potential_avg {d : ℕ} (hd : 2 ≤ d) (hPot : PotentialAvgHyp d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
        ∀ (z : Sphere d) {r : ℝ} (closed : Bool), 0 ≤ r → r ≤ Real.sqrt 2 →
          let S_cap : Set (Sphere d) :=
            {y : Sphere d | if closed then ‖y.1 - z.1‖ ≤ r else ‖y.1 - z.1‖ < r}
          |(∑ j : Fin N, S_cap.indicator (fun _ => (1 : ℝ)) (x j)) -
              (N : ℝ) * (capA d r / capA d 2)| ≤
            C * (1 + r / hScale d N) ^ (d - 1) := by
  obtain ⟨c0, N0, C_ref, hc0_pos, hc0_le, hN0, hCref_pos, href⟩ := refined_smooth_count_bound hd hPot
  obtain ⟨C_12, hC12_pos, hC12⟩ := coarse_smooth_count_bound hd
  obtain ⟨C_pack, hCpack_pos, hpack⟩ := cap_point_count_le hd
  obtain ⟨C_shell, hCshell_pos, hshell⟩ := shell_lattice_card_le hd
  obtain ⟨M_θ, hMθ_ge1, hθ_bd⟩ := smoothTransition_deriv_bound4
  obtain ⟨P⟩ := exists_pouData (d + 1) (by omega)
  have hcap_pos : 0 < capA d 2 := capA_two_pos hd
  have hP0 : 0 ≤ P.C := by linarith [P.hC]
  let C_smallN : ℝ := max (N0 : ℝ) ((64 / c0) ^ d)
  let C_smallR : ℝ := C_pack * (1 + (64 : ℝ) ^ d) + (64 : ℝ) ^ d / ((d : ℝ) * capA d 2)
  let t_fix : ℝ := (1 / 8 : ℝ) / ((d + 1 : ℕ) : ℝ)
  let C_top_a : ℝ := C_12 * (1024 * (384 * M_θ)) * (3 : ℝ) ^ (d - 1)
  let C_top_B : ℝ := 4 * (4 * P.C * ((d + 1 : ℕ) : ℝ) ^ 4) * ((384 * M_θ) * (16 / c0) ^ 2)
  let C_top_b : ℝ := (2 * (2 / t_fix + 3)) ^ (d + 1) * (C_12 * C_top_B * (1 + 1 / c0) ^ (d - 1))
  let C_top : ℝ := max C_top_a C_top_b
  let q1 : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 80)
  have hq1_pos : 0 < q1 := Real.rpow_pos_of_pos two_pos _
  have hq1_lt1 : q1 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let C_prod4 : ℝ := 16 * (16 * P.C * ((d + 1 : ℕ) : ℝ) ^ 4) * (2 * (384 * M_θ))
  let C_dyad : ℝ := C_shell * (C_ref * C_prod4) * (1 / (1 - q1) + 1)
  let C_main : ℝ := (C_top + C_dyad) + (2 : ℝ) ^ (d - 1) / capA d 2
  let C : ℝ := max C_smallN (max C_smallR C_main)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (lt_of_lt_of_le (by positivity : (0 : ℝ) < (64 / c0) ^ d) (le_max_right _ _))
      (le_max_left _ _)
  refine ⟨C, hC_pos, fun {N} hN {x} hx z {r} closed hr0 hr_sq2 => ?_⟩
  intro S_cap
  let h := hScale d N
  let ind : Sphere d → ℝ := S_cap.indicator (fun _ => (1 : ℝ))
  have hh_pos : 0 < h := hScale_pos (by omega)
  have hr_le2 : r ≤ 2 := hr_sq2.trans (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
  have hpow1_ge1 : (1 : ℝ) ≤ (1 + r / h) ^ (d - 1) := one_le_pow₀ (by linarith [div_nonneg hr0 hh_pos.le])
  have hrh_le_1rh : (r / h) ^ (d - 1) ≤ (1 + r / h) ^ (d - 1) :=
    pow_le_pow_left₀ (div_nonneg hr0 hh_pos.le) (by linarith) (d - 1)
  have hcap_01 : 0 ≤ capA d r / capA d 2 ∧ capA d r / capA d 2 ≤ 1 := by
    have hsig : (σ d).real S_cap = capA d r / capA d 2 := by
      cases closed
      · exact σ_openCap hd z hr0 hr_le2
      · exact σ_closedCap hd z hr0 hr_le2
    rw [← hsig]
    refine ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (subset_univ _))).trans (by rw [measure_univ, ENNReal.toReal_one])⟩
  have hsum_nn : 0 ≤ ∑ j : Fin N, ind (x j) :=
    Finset.sum_nonneg fun j _ => by by_cases hj : x j ∈ S_cap <;> simp [ind, hj]
  by_cases hsmallN : N < N0 ∨ c0 / 64 < h
  · have hN_le : (N : ℝ) ≤ C_smallN := by
      rcases hsmallN with hlt | hbig_h
      · exact le_trans (by exact_mod_cast hlt.le) (le_max_left _ _)
      · have hN_eq : (N : ℝ) = h⁻¹ ^ d := by
          rw [inv_pow, show h ^ d = (N : ℝ)⁻¹ from hScale_pow_d (by omega) (by omega), inv_inv]
        have hinv_le : h⁻¹ ≤ 64 / c0 := by rw [inv_eq_one_div, div_le_div_iff₀ hh_pos hc0_pos]; linarith
        rw [hN_eq]; exact (pow_le_pow_left₀ (inv_nonneg.mpr hh_pos.le) hinv_le d).trans (le_max_right _ _)
    have hcnt_le : ∑ j : Fin N, ind (x j) ≤ (N : ℝ) :=
      (Finset.sum_le_sum (g := fun _ : Fin N => (1 : ℝ)) fun j _ => by
        by_cases hj : x j ∈ S_cap <;> simp [ind, hj]).trans_eq (by simp)
    have hexp_le : (N : ℝ) * (capA d r / capA d 2) ≤ (N : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg N) hcap_01.2
    have hexp_nn : 0 ≤ (N : ℝ) * (capA d r / capA d 2) := mul_nonneg (Nat.cast_nonneg N) hcap_01.1
    have habs : |(∑ j : Fin N, ind (x j)) - (N : ℝ) * (capA d r / capA d 2)| ≤ (N : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hC_ge : C_smallN ≤ C := le_max_left _ _
    nlinarith [habs, hN_le, hC_ge, hpow1_ge1, hC_pos]
  · push Not at hsmallN; rcases hsmallN with ⟨hN_ge, hh_le_c0⟩
    by_cases hsmallR : r ≤ 64 * h
    · let r' : ℝ := max r h
      have hr'_pos : 0 < r' := lt_of_lt_of_le hh_pos (le_max_right _ _)
      have hcnt_le : ∑ j : Fin N, ind (x j) ≤ C_pack * (1 + (64 : ℝ) ^ d) := by
        let F : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => ‖(x j).1 - z.1‖ ≤ r')
        have h1 : ∑ j : Fin N, ind (x j) ≤ (F.card : ℝ) := by
          refine (Finset.sum_le_sum fun j _ => ?_).trans (by simp : (∑ j : Fin N, if j ∈ F then (1 : ℝ) else 0) ≤ _)
          by_cases hj : x j ∈ S_cap
          · have hrr' : ‖(x j).1 - z.1‖ ≤ r' := by
              have hle : r ≤ r' := le_max_left _ _
              cases closed <;> (simp only [S_cap, mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte] at hj; linarith)
            have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrr'⟩
            simp [ind, Set.indicator_of_mem hj, hjF]
          · simp [ind, Set.indicator_of_notMem hj]; split_ifs <;> norm_num
        have h3 : (r' / h) ^ d ≤ (64 : ℝ) ^ d :=
          pow_le_pow_left₀ (div_nonneg hr'_pos.le hh_pos.le) ((div_le_iff₀ hh_pos).mpr (max_le hsmallR (by linarith))) d
        exact h1.trans ((hpack hN hx z hr'_pos).trans (mul_le_mul_of_nonneg_left (by linarith) hCpack_pos.le))
      have hexp_le : (N : ℝ) * (capA d r / capA d 2) ≤ (64 : ℝ) ^ d / ((d : ℝ) * capA d 2) := by
        have h1 : capA d r / capA d 2 ≤ r ^ d / ((d : ℝ) * capA d 2) := by
          simpa [div_div] using div_le_div_of_nonneg_right (capA_le_div hd hr0 hr_le2) hcap_pos.le
        have hNrd : (N : ℝ) * r ^ d ≤ (64 : ℝ) ^ d := by
          rw [show (N : ℝ) = (h ^ d)⁻¹ by rw [show h ^ d = (N : ℝ)⁻¹ from hScale_pow_d (by omega) (by omega), inv_inv],
            ← div_eq_inv_mul, ← div_pow]
          exact pow_le_pow_left₀ (div_nonneg hr0 hh_pos.le) ((div_le_iff₀ hh_pos).mpr hsmallR) d
        exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)).trans
          ((le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hNrd (by positivity)))
      have habs : |(∑ j : Fin N, ind (x j)) - (N : ℝ) * (capA d r / capA d 2)| ≤ C_smallR := by
        rw [abs_le]; dsimp [C_smallR]; constructor <;> linarith [mul_nonneg (Nat.cast_nonneg N) hcap_01.1]
      have hC_ge : C_smallR ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      nlinarith [habs, hC_ge, hpow1_ge1, hC_pos]
    · have h64h_lt_r : 64 * h < r := lt_of_not_ge hsmallR
      have hr_pos : 0 < r := by linarith
      have henv_bd : ∀ upper : Bool,
          let env : ℝ → E d → ℝ := fun a u =>
            if upper then radialCut z.1 r (r + a) u else radialCut z.1 (r - a) r u
          |capDisc x (env h)| ≤ (C_top + C_dyad) * (r / h) ^ (d - 1) := by
        intro upper env
        have henv_props : ∀ a : ℝ, 0 < a → a ≤ r / 4 →
            ContDiff ℝ (⊤ : ℕ∞) (env a) ∧ (∀ u, ‖u - z.1‖ ≤ r - a → env a u = 1) ∧
            (∀ u, r + a ≤ ‖u - z.1‖ → env a u = 0) ∧
            (∀ k ≤ 4, ∀ u : E d, ‖iteratedFDeriv ℝ k (env a) u‖ ≤ (384 * M_θ) * a ^ (-(k : ℤ))) := by
          intro a ha har; cases upper
          · have hp := radialCut_properties hMθ_ge1 hθ_bd z.1 (r - a) r (by linarith) (by linarith)
            rw [show r - (r - a) = a by ring] at hp; dsimp only [env, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hp.1, hp.2.2.1, fun u hu => hp.2.2.2.1 u (by linarith), hp.2.2.2.2⟩
          · have hp := radialCut_properties hMθ_ge1 hθ_bd z.1 r (r + a) hr_pos (by linarith)
            rw [show r + a - r = a by ring] at hp; dsimp only [env, ↓reduceIte]
            exact ⟨hp.1, fun u hu => hp.2.2.1 u (by linarith), hp.2.2.2.1, hp.2.2.2.2⟩
        let a_max : ℝ := min (r / 8) (c0 / 32)
        obtain ⟨J, h2J_le, hamax_lt⟩ := exists_dyadic_top hh_pos (le_min (by linarith) (by linarith) : h ≤ a_max)
        let aSeq : ℕ → ℝ := fun j => (2 : ℝ) ^ j * h
        have ha_pos : ∀ j, 0 < aSeq j := fun j => by dsimp [aSeq]; positivity
        have haJ_gt : a_max / 2 < aSeq J := by
          have : (2 : ℝ) ^ (J + 1) * h = 2 * aSeq J := by dsimp [aSeq]; rw [pow_succ']; ring
          linarith
        have ha_le_r4 : ∀ j ≤ J, aSeq j ≤ r / 4 := fun j hj => by
          have h1 : aSeq j ≤ aSeq J := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hh_pos.le
          linarith [min_le_left (r / 8) (c0 / 32)]
        have hteles : capDisc x (env h) = capDisc x (env (aSeq J)) +
            ∑ j ∈ Finset.range J, capDisc x (fun u => env (aSeq j) u - env (aSeq (j + 1)) u) := by
          have heach : ∀ j ∈ Finset.range J,
              capDisc x (fun u => env (aSeq j) u - env (aSeq (j + 1)) u) =
              capDisc x (env (aSeq j)) - capDisc x (env (aSeq (j + 1))) := fun j hj => by
            have hj_lt : j < J := Finset.mem_range.mp hj
            have hi1 : Integrable (fun y : Sphere d => env (aSeq j) y.1) (σ d) :=
              ((henv_props (aSeq j) (ha_pos j) (ha_le_r4 j hj_lt.le)).1.continuous.comp
                continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            have hi2 : Integrable (fun y : Sphere d => env (aSeq (j + 1)) y.1) (σ d) :=
              ((henv_props (aSeq (j + 1)) (ha_pos (j + 1)) (ha_le_r4 (j + 1) (by omega))).1.continuous.comp
                continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            dsimp [capDisc]; rw [Finset.sum_sub_distrib, integral_sub hi1 hi2]; ring
          rw [Finset.sum_congr rfl heach, Finset.sum_range_sub' (fun j => capDisc x (env (aSeq j))) J,
            show aSeq 0 = h by simp [aSeq]]; ring
        have hpJ := henv_props (aSeq J) (ha_pos J) (ha_le_r4 J le_rfl)
        have hTop : |capDisc x (env (aSeq J))| ≤ C_top * (r / h) ^ (d - 1) :=
          env_top_core_bound hd hN P hc0_pos hc0_le hC12_pos hMθ_ge1 z (hC12 hN hx)
            h64h_lt_r (ha_pos J) h2J_le haJ_gt hpJ.1 hpJ.2.2.1 hpJ.2.2.2
        have hLayer : ∀ j ∈ Finset.range J,
            |capDisc x (fun u => env (aSeq j) u - env (aSeq (j + 1)) u)| ≤
              C_shell * (C_ref * C_prod4) * (q1 ^ j + aSeq j) * (r / h) ^ (d - 1) := fun j hj => by
          have hj_lt : j < J := Finset.mem_range.mp hj
          have ha2_eq : aSeq (j + 1) = 2 * aSeq j := by dsimp [aSeq]; rw [pow_succ']; ring
          have ha2_le : 2 * aSeq j ≤ a_max := by
            rw [← ha2_eq]
            exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hh_pos.le).trans h2J_le
          have h16a : 16 * aSeq j ≤ r := by linarith [min_le_left (r / 8) (c0 / 32)]
          have hac0 : aSeq j ≤ c0 / 32 := by linarith [min_le_right (r / 8) (c0 / 32)]
          have hp1 := henv_props (aSeq j) (ha_pos j) (by linarith)
          have hp2 := henv_props (2 * aSeq j) (by linarith [ha_pos j]) (by linarith)
          rw [ha2_eq]
          refine env_dyadic_layer_bound hd hN P hCref_pos hMθ_ge1 hshell z
            (href hN_ge hx) hr_sq2 h16a hac0 ((hp1.1.sub hp2.1).of_le (by simp))
            (fun u hu => by
              rcases lt_or_ge (‖u - z.1‖ - r) 0 with hneg | hpos
              · rw [abs_of_neg hneg] at hu; rw [hp1.2.1 u (by linarith), hp2.2.1 u (by linarith), sub_self]
              · rw [abs_of_nonneg hpos] at hu; rw [hp1.2.2.1 u (by linarith), hp2.2.2.1 u (by linarith), sub_self])
            (fun k hk u => by
              have hsub := iteratedFDeriv_sub_apply (x := u) (i := k)
                (hp1.1.contDiffAt.of_le (by simp)) (hp2.1.contDiffAt.of_le (by simp))
              have hpow : (2 * aSeq j) ^ (-(k : ℤ)) ≤ (aSeq j) ^ (-(k : ℤ)) := by
                rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
                exact inv_anti₀ (pow_pos (ha_pos j) k) (pow_le_pow_left₀ (ha_pos j).le (by linarith [ha_pos j]) k)
              change ‖iteratedFDeriv ℝ k (env (aSeq j) - env (2 * aSeq j)) u‖ ≤ 2 * (384 * M_θ) * (aSeq j) ^ (-(k : ℤ))
              rw [hsub]
              have hle1 := hp1.2.2.2 k hk u
              have hle2 := (hp2.2.2.2 k hk u).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
              exact (norm_sub_le _ _).trans (by linarith))
        have hgeom_q1 : ∑ j ∈ Finset.range J, q1 ^ j ≤ 1 / (1 - q1) := geom_sum_le_inv hq1_pos.le hq1_lt1 J
        have hgeom_a : ∑ j ∈ Finset.range J, aSeq j ≤ 1 := by
          have hsum : ∑ j ∈ Finset.range J, aSeq j = ((2 : ℝ) ^ J - 1) * h := by
            dsimp [aSeq]; rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
          have hJ_le : aSeq J ≤ c0 / 32 := h2J_le.trans (min_le_right _ _)
          dsimp [aSeq] at hJ_le; rw [hsum]; linarith
        have hDyad : |∑ j ∈ Finset.range J, capDisc x (fun u => env (aSeq j) u - env (aSeq (j + 1)) u)| ≤
            C_dyad * (r / h) ^ (d - 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hLayer).trans ?_)
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hgeom_q1, hgeom_a]) (by positivity))
            (pow_nonneg (div_nonneg hr0 hh_pos.le) _)
        rw [hteles]; exact (abs_add_le _ _).trans (by linarith)
      have hmain_bd := finest_shell_sandwich hd hN hMθ_ge1 hθ_bd z closed
        h64h_lt_r hr_sq2 (by simpa using henv_bd true) (by simpa using henv_bd false)
      have hC_ge : C_main ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      exact hmain_bd.trans ((mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (div_nonneg hr0 hh_pos.le) _)).trans
        (mul_le_mul_of_nonneg_left hrh_le_1rh hC_pos.le))

/-! ### Section 5: Exact Bridge to Frozen Template `GeoNewtonianCapEndpoint` -/

/-- Exact endpoint theorem matching the frozen `GeoNewtonianCapEndpoint.lean` specification. -/
theorem cap_endpoint_of_potential_avg (d : ℕ) (hd : 2 ≤ d) (hPot : PotentialAvgHyp d) : (by
  classical
  exact (let s := (d : ℝ) - 1
    let X := Fin (d + 1) → ℝ
    let sphere := fun x : X => ∑ i, (x i) ^ 2 = 1
    let chord := fun x y : X => Real.sqrt (∑ i, (x i - y i) ^ 2)
    let kernel := fun r : ℝ =>
      if 0 < s then r ^ (-s) else if s = 0 then -Real.log r else -(r ^ (-s))
    let h := fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / d)
    let admissible := fun (N : ℕ) (x : Fin N → X) =>
      (∀ i, sphere (x i)) ∧ (0 ≤ s → Function.Injective x)
    let cost := fun (N : ℕ) (x : Fin N → X) =>
      ∑ i, ∑ j, if i = j then (0 : ℝ) else kernel (chord (x i) (x j))
    let best := fun (N : ℕ) (x : Fin N → X) =>
      admissible N x ∧ ∀ y, admissible N y → cost N x ≤ cost N y
    let A := fun r : ℝ => ∫ t in (0 : ℝ)..r, t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)
    let cnt := fun (N : ℕ) (x : Fin N → X) z r (closed : Bool) =>
      ((Finset.univ.filter (fun i => if closed then chord z (x i) ≤ r else chord z (x i) < r)).card : ℝ)
    let expected := fun (N : ℕ) (r : ℝ) => (N : ℝ) * A r / A 2
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ x, best N x →
        ∀ (z : X) (r : ℝ) (closed : Bool), sphere z → 0 ≤ r → r ≤ Real.sqrt 2 →
          let t := r / h N
          let error := |cnt N x z r closed - expected N r|
          error ≤ C * (1 + t) ^ (d - 1))) := by
  classical
  obtain ⟨C, hC_pos, hmain⟩ := sphere_cap_endpoint_of_potential_avg hd hPot
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs_pos : 0 < (d : ℝ) - 1 := by linarith
  refine ⟨C, hC_pos, fun N hN x hx z r closed hz hr0 hr_sq2 => ?_⟩
  let xS : Fin N → Sphere d := fun i =>
    ⟨toE (x i), by
      simp only [Sphere, Metric.mem_sphere, dist_zero_right]
      exact (norm_toE_eq_one_iff (x i)).mpr (hx.1.1 i)⟩
  have hcost_eq : ∀ u : Fin N → Sphere d, newtonCost d N u =
      ∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ)
        else (if 0 < (d : ℝ) - 1 then (Real.sqrt (∑ k, (fromE (u i).1 k - fromE (u j).1 k) ^ 2)) ^ (-((d : ℝ) - 1))
          else if (d : ℝ) - 1 = 0 then -Real.log (Real.sqrt (∑ k, (fromE (u i).1 k - fromE (u j).1 k) ^ 2))
          else -((Real.sqrt (∑ k, (fromE (u i).1 k - fromE (u j).1 k) ^ 2)) ^ (-((d : ℝ) - 1)))) := fun u => by
    unfold newtonCost
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
    · simp only [hij, ↓reduceIte, hs_pos]
      have hto : ∀ k : Fin N, toE (fromE (u k).1) = (u k).1 := fun _ => rfl
      rw [← hto i, ← hto j, dist_toE_eq_chord]; rfl
  have hxS_min : IsNewtonMinimizer d N xS := by
    refine ⟨fun i j hij => hx.1.2 hs_pos.le (congrArg fromE (congrArg Subtype.val hij)), fun yS hyS_inj => ?_⟩
    let y : Fin N → (Fin (d + 1) → ℝ) := fun i => fromE (yS i).1
    have hy_adm : (∀ i, ∑ k, (y i k) ^ 2 = 1) ∧ (0 ≤ (d : ℝ) - 1 → Function.Injective y) :=
      ⟨fun i => (norm_toE_eq_one_iff (y i)).mp (norm_sphere_val (yS i)),
       fun _ i j hij => hyS_inj (Subtype.ext (congrArg toE hij))⟩
    rw [hcost_eq xS, hcost_eq yS]
    exact hx.2 y hy_adm
  let zS : Sphere d :=
    ⟨toE z, by simp only [Sphere, Metric.mem_sphere, dist_zero_right]; exact (norm_toE_eq_one_iff z).mpr hz⟩
  have hres := hmain hN hxS_min zS closed hr0 hr_sq2
  let S_cap : Set (Sphere d) :=
    {y : Sphere d | if closed then ‖y.1 - zS.1‖ ≤ r else ‖y.1 - zS.1‖ < r}
  have hcnt_eq : ((Finset.univ.filter (fun i : Fin N =>
      if closed then Real.sqrt (∑ k, (z k - x i k) ^ 2) ≤ r
      else Real.sqrt (∑ k, (z k - x i k) ^ 2) < r)).card : ℝ) =
      ∑ j : Fin N, S_cap.indicator (fun _ => (1 : ℝ)) (xS j) := by
    rw [Finset.sum_indicator_eq_sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_cap, mem_ofPred_eq]
    have hdist : Real.sqrt (∑ k, (z k - x i k) ^ 2) = ‖(xS i).1 - zS.1‖ := by
      change Real.sqrt (∑ k, (z k - x i k) ^ 2) = ‖toE (x i) - toE z‖
      rw [norm_sub_rev, dist_toE_eq_chord]
    rw [hdist]
  have hexp_eq : (N : ℝ) * capA d r / capA d 2 = (N : ℝ) * (capA d r / capA d 2) :=
    mul_div_assoc _ _ _
  dsimp only
  change |((Finset.univ.filter (fun i : Fin N =>
      if closed then Real.sqrt (∑ k, (z k - x i k) ^ 2) ≤ r
      else Real.sqrt (∑ k, (z k - x i k) ^ 2) < r)).card : ℝ) -
      (N : ℝ) * capA d r / capA d 2| ≤ C * (1 + r / hScale d N) ^ (d - 1)
  rw [hcnt_eq, hexp_eq]
  exact hres

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CapEndpoint
