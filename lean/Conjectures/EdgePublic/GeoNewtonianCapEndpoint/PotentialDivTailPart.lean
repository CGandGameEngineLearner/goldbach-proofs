import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereCountGauss
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailFarMed

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv (exists_smooth_step)
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereCountGauss
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailBase
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailFarMed

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailPart

/-! ### Section 1: Tensor-Product `C^2` Cutoff Bounds and Pullback Localization on `E d` -/

/-- `C^2` product bound on any normed space (generalizing `norm_iteratedFDeriv_mul_le_two`). -/
lemma mul_C2_bound {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f g : E' → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {Bf Bg r : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hr : 0 < r)
    (hf0 : ∀ y, |f y| ≤ Bf) (hf1 : ∀ y, ‖fderiv ℝ f y‖ ≤ Bf * r⁻¹)
    (hf2 : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ Bf * r ^ (-2 : ℝ))
    (hg0 : ∀ y, |g y| ≤ Bg) (hg1 : ∀ y, ‖fderiv ℝ g y‖ ≤ Bg * r⁻¹)
    (hg2 : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ Bg * r ^ (-2 : ℝ)) :
    (∀ y, |f y * g y| ≤ 4 * (Bf * Bg)) ∧
    (∀ y, ‖fderiv ℝ (fun u => f u * g u) y‖ ≤ (4 * (Bf * Bg)) * r⁻¹) ∧
    (∀ y, ‖iteratedFDeriv ℝ 2 (fun u => f u * g u) y‖ ≤ (4 * (Bf * Bg)) * r ^ (-2 : ℝ)) := by
  have hr2 : r⁻¹ * r⁻¹ = r ^ (-2 : ℝ) := by
    rw [show r⁻¹ * r⁻¹ = (r ^ 2)⁻¹ by field_simp [hr.ne'], ← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le]; norm_num
  have hmul : ∀ (k : ℕ) (hk : k ≤ 2) (y : E'),
      ‖iteratedFDeriv ℝ k (fun u => f u * g u) y‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f y‖ * ‖iteratedFDeriv ℝ (k - i) g y‖ :=
    fun k hk y => by simpa [smul_eq_mul] using norm_iteratedFDeriv_smul_le hf hg y (by exact_mod_cast hk)
  refine ⟨fun y => by rw [abs_mul]; exact (mul_le_mul (hf0 y) (hg0 y) (abs_nonneg _) hBf).trans (by nlinarith [mul_nonneg hBf hBg]),
    fun y => ?_, fun y => ?_⟩
  · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    refine (hmul 1 (by omega) y).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self,
      Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.reduceSub,
      norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_eq_abs]
    have h1 := mul_le_mul (hf0 y) (hg1 y) (norm_nonneg _) hBf
    have h2 := mul_le_mul (hf1 y) (hg0 y) (abs_nonneg _) (by positivity)
    have h1' : Bf * (Bg * r⁻¹) = (Bf * Bg) * r⁻¹ := by ring
    have h2' : (Bf * r⁻¹) * Bg = (Bf * Bg) * r⁻¹ := by ring
    linarith [show 0 ≤ (Bf * Bg) * r⁻¹ by positivity]
  · refine (hmul 2 le_rfl y).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self,
      Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.reduceSub,
      show Nat.choose 2 1 = 2 by rfl, Nat.cast_ofNat,
      norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_eq_abs]
    have h1 := mul_le_mul (hf0 y) (hg2 y) (norm_nonneg _) hBf
    have h2 := mul_le_mul (hf1 y) (hg1 y) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul (hf2 y) (hg0 y) (abs_nonneg _) (by positivity)
    have h1' : Bf * (Bg * r ^ (-2 : ℝ)) = (Bf * Bg) * r ^ (-2 : ℝ) := by ring
    have h2' : (Bf * r⁻¹) * (Bg * r⁻¹) = (Bf * Bg) * r ^ (-2 : ℝ) := by rw [← hr2]; ring
    have h3' : (Bf * r ^ (-2 : ℝ)) * Bg = (Bf * Bg) * r ^ (-2 : ℝ) := by ring
    linarith

private lemma norm_iteratedFDeriv_two_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

/-- Second-order chain rule norm bound at a point `y` (for arbitrary normed spaces). -/
lemma comp_two_norm_le {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {g : E₂ → E₃} {f : E₁ → E₂} {y : E₁}
    (hg : ContDiffAt ℝ 2 g (f y)) (hf : ContDiffAt ℝ 2 f y) :
    ‖iteratedFDeriv ℝ 2 (g ∘ f) y‖ ≤
      ‖iteratedFDeriv ℝ 2 g (f y)‖ * ‖fderiv ℝ f y‖ ^ 2 +
        ‖fderiv ℝ g (f y)‖ * ‖iteratedFDeriv ℝ 2 f y‖ := by
  have h1 : fderiv ℝ (g ∘ f) =ᶠ[𝓝 y] fun z => (fderiv ℝ g (f z)).comp (fderiv ℝ f z) := by
    have hg_ev : ∀ᶠ w in 𝓝 (f y), DifferentiableAt ℝ g w :=
      (hg.eventually (by simp : ((2 : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))).mono fun w hw => hw.differentiableAt (by norm_num)
    have hf_ev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
      (hf.eventually (by simp : ((2 : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))).mono fun z hz => hz.differentiableAt (by norm_num)
    filter_upwards [hf.continuousAt.eventually hg_ev, hf_ev] with z hgz hfz
    exact (hgz.hasFDerivAt.comp z hfz.hasFDerivAt).fderiv
  have hd_g : HasFDerivAt (fun z => fderiv ℝ g (f z))
      ((fderiv ℝ (fderiv ℝ g) (f y)).comp (fderiv ℝ f y)) y :=
    ((hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero).hasFDerivAt.comp y
      (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hd_f : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := hd_g.clm_comp hd_f
  rw [norm_iteratedFDeriv_two_eq, h1.fderiv_eq, hcomp.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖(fderiv ℝ g (f y)).comp (fderiv ℝ (fderiv ℝ f) y v) +
      ((fderiv ℝ (fderiv ℝ g) (f y)).comp (fderiv ℝ f y) v).comp (fderiv ℝ f y)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  have hA : ‖(fderiv ℝ g (f y)).comp (fderiv ℝ (fderiv ℝ f) y v)‖ ≤
      ‖fderiv ℝ g (f y)‖ * ‖iteratedFDeriv ℝ 2 f y‖ * ‖v‖ := by
    calc _ ≤ ‖fderiv ℝ g (f y)‖ * ‖fderiv ℝ (fderiv ℝ f) y v‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ g (f y)‖ * (‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((fderiv ℝ (fderiv ℝ f) y).le_opNorm v) (norm_nonneg _)
      _ = ‖fderiv ℝ g (f y)‖ * ‖iteratedFDeriv ℝ 2 f y‖ * ‖v‖ := by rw [norm_iteratedFDeriv_two_eq]; ring
  have hB : ‖((fderiv ℝ (fderiv ℝ g) (f y)).comp (fderiv ℝ f y) v).comp (fderiv ℝ f y)‖ ≤
      ‖iteratedFDeriv ℝ 2 g (f y)‖ * ‖fderiv ℝ f y‖ ^ 2 * ‖v‖ := by
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ g) (f y) (fderiv ℝ f y v)‖ * ‖fderiv ℝ f y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ g) (f y)‖ * (‖fderiv ℝ f y‖ * ‖v‖)) * ‖fderiv ℝ f y‖ :=
          mul_le_mul_of_nonneg_right
            (((fderiv ℝ (fderiv ℝ g) (f y)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((fderiv ℝ f y).le_opNorm v) (norm_nonneg _))) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 2 g (f y)‖ * ‖fderiv ℝ f y‖ ^ 2 * ‖v‖ := by rw [norm_iteratedFDeriv_two_eq]; ring
  linarith

/-- `C^2` bounds for a tensor product `u ↦ ∏ i : Fin d, f i (u_i / t)` on `Ed d`. -/
lemma prod_coord_C2_bounds {d : ℕ} {f : Fin d → ℝ → ℝ} {K t : ℝ}
    (hK : 1 ≤ K) (ht : 0 < t)
    (hf_cd : ∀ i : Fin d, ContDiff ℝ 2 (f i))
    (hf0 : ∀ i s, |f i s| ≤ K)
    (hf1 : ∀ i s, |deriv (f i) s| ≤ K)
    (hf2 : ∀ i s, |deriv (deriv (f i)) s| ≤ K) :
    let φ : Ed d → ℝ := fun u => ∏ i : Fin d, f i (u.ofLp i / t)
    ContDiff ℝ 2 φ ∧
    (∀ u : Ed d, |φ u| ≤ (4 * K) ^ d) ∧
    (∀ u : Ed d, ‖fderiv ℝ φ u‖ ≤ (4 * K) ^ d * t⁻¹) ∧
    (∀ u : Ed d, ‖iteratedFDeriv ℝ 2 φ u‖ ≤ (4 * K) ^ d * t ^ (-2 : ℝ)) := by
  intro φ
  have hfac : ∀ i : Fin d,
      let g : Ed d → ℝ := fun u => f i (u.ofLp i / t)
      ContDiff ℝ 2 g ∧
      (∀ u, |g u| ≤ K) ∧
      (∀ u, ‖fderiv ℝ g u‖ ≤ K * t⁻¹) ∧
      (∀ u, ‖iteratedFDeriv ℝ 2 g u‖ ≤ K * t ^ (-2 : ℝ)) := fun i => by
    let L : Ed d →L[ℝ] ℝ := t⁻¹ • (EuclideanSpace.proj i)
    have hL_norm : ‖L‖ ≤ t⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change |t⁻¹ * v.ofLp i| ≤ t⁻¹ * ‖v‖
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht)]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i) (inv_nonneg.mpr ht.le)
    have hge : (fun u : Ed d => f i (u.ofLp i / t)) = (f i) ∘ L := by
      funext u; simp [L, div_eq_inv_mul]
    rw [hge]
    refine ⟨(hf_cd i).comp L.contDiff, fun u => hf0 i _, fun u => ?_, fun u => ?_⟩
    · have hfd : fderiv ℝ ((f i) ∘ L) u = (fderiv ℝ (f i) (L u)).comp L :=
        (((hf_cd i).differentiable (by norm_num) (L u)).hasFDerivAt.comp u L.hasFDerivAt).fderiv
      rw [hfd]
      calc ‖(fderiv ℝ (f i) (L u)).comp L‖ ≤ ‖fderiv ℝ (f i) (L u)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = |deriv (f i) (L u)| * ‖L‖ := by rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
        _ ≤ K * t⁻¹ := mul_le_mul (hf1 i _) hL_norm (norm_nonneg L) (by linarith)
    · rw [ContinuousLinearMap.iteratedFDeriv_comp_right L (hf_cd i) u le_rfl]
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      have hd2_norm : ‖iteratedFDeriv ℝ 2 (f i) (L u)‖ = |deriv (deriv (f i)) (L u)| := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one, Real.norm_eq_abs]
      have hprod_L : ∏ j : Fin 2, ‖L (m j)‖ ≤ t ^ (-2 : ℝ) * ∏ j : Fin 2, ‖m j‖ := by
        simp only [Fin.prod_univ_two]
        have h0 : ‖L (m 0)‖ ≤ t⁻¹ * ‖m 0‖ := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))
        have h1 : ‖L (m 1)‖ ≤ t⁻¹ * ‖m 1‖ := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))
        have ht2 : t⁻¹ * t⁻¹ = t ^ (-2 : ℝ) := by
          rw [show t⁻¹ * t⁻¹ = (t ^ 2)⁻¹ by field_simp [ht.ne'], ← Real.rpow_natCast t 2, ← Real.rpow_neg ht.le]; norm_num
        calc ‖L (m 0)‖ * ‖L (m 1)‖ ≤ (t⁻¹ * ‖m 0‖) * (t⁻¹ * ‖m 1‖) := mul_le_mul h0 h1 (norm_nonneg _) (by positivity)
          _ = (t⁻¹ * t⁻¹) * (‖m 0‖ * ‖m 1‖) := by ring
          _ = t ^ (-2 : ℝ) * (‖m 0‖ * ‖m 1‖) := by rw [ht2]
      calc ‖iteratedFDeriv ℝ 2 (f i) (L u) (fun j => L (m j))‖
          ≤ ‖iteratedFDeriv ℝ 2 (f i) (L u)‖ * ∏ j, ‖L (m j)‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ K * (t ^ (-2 : ℝ) * ∏ j, ‖m j‖) := by
            rw [hd2_norm]; exact mul_le_mul (hf2 i _) hprod_L (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith)
        _ = K * t ^ (-2 : ℝ) * ∏ j, ‖m j‖ := by ring
  -- Induction over `s : Finset (Fin d)`
  have hind : ∀ s : Finset (Fin d),
      let Ps : Ed d → ℝ := fun u => ∏ i ∈ s, f i (u.ofLp i / t)
      ContDiff ℝ 2 Ps ∧
      (∀ u, |Ps u| ≤ (4 * K) ^ s.card) ∧
      (∀ u, ‖fderiv ℝ Ps u‖ ≤ (4 * K) ^ s.card * t⁻¹) ∧
      (∀ u, ‖iteratedFDeriv ℝ 2 Ps u‖ ≤ (4 * K) ^ s.card * t ^ (-2 : ℝ)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨contDiff_const, fun _ => by simp,
        fun u => by
          simp only [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul]
          rw [fderiv_const_apply (1 : ℝ), norm_zero]; positivity,
        fun u => by
          simp only [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul]
          have h0 : iteratedFDeriv ℝ 2 (fun _ : Ed d => (1 : ℝ)) u = 0 := by rw [iteratedFDeriv_succ_const]; rfl
          rw [h0, norm_zero]; positivity⟩
    | @insert a s ha ih =>
      have heq : (fun u : Ed d => ∏ i ∈ insert a s, f i (u.ofLp i / t)) =
          fun u => f a (u.ofLp a / t) * ∏ i ∈ s, f i (u.ofLp i / t) := funext fun u => Finset.prod_insert ha
      rw [heq, Finset.card_insert_of_notMem ha, pow_succ']
      have ha' := hfac a
      have hmul := mul_C2_bound ha'.1 ih.1 (by linarith) (by positivity) ht ha'.2.1 ha'.2.2.1 ha'.2.2.2
        ih.2.1 ih.2.2.1 ih.2.2.2
      refine ⟨ha'.1.mul ih.1,
        fun u => (hmul.1 u).trans_eq (by ring),
        fun u => (hmul.2.1 u).trans_eq (by ring),
        fun u => (hmul.2.2 u).trans_eq (by ring)⟩
  simpa [Finset.card_univ, Fintype.card_fin] using hind Finset.univ

private lemma hasFDerivAt_inner_self {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (z : E') :
    HasFDerivAt (fun w : E' => inner ℝ w w) ((2 : ℝ) • innerSL ℝ z) z := by
  have h := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
  have hL : (2 : ℝ) • innerSL ℝ z =
      (fderivInnerCLM ℝ (z, z)).comp ((ContinuousLinearMap.id ℝ E').prod (ContinuousLinearMap.id ℝ E')) := by
    ext v; simp [fderivInnerCLM_apply, real_inner_comm, two_smul]
  rw [hL]; exact h

private lemma iteratedFDeriv_const_sub {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (c : ℝ) {g : E' → ℝ} {x : E'} (hg : ContDiffAt ℝ 2 g x) :
    iteratedFDeriv ℝ 2 (fun z => c - g z) x = -iteratedFDeriv ℝ 2 g x := by
  have h1 := iteratedFDeriv_sub_apply (f := fun _ : E' => c) (g := g) (x := x) (i := 2) contDiffAt_const hg
  have h0 : iteratedFDeriv ℝ 2 (fun _ : E' => c) x = 0 := by rw [iteratedFDeriv_succ_const]; rfl
  change iteratedFDeriv ℝ 2 ((fun _ : E' => c) - g) x = -iteratedFDeriv ℝ 2 g x
  rw [h1, h0, zero_sub]

private lemma pullback_eta_rad_bounds {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {θ : ℝ → ℝ} {K_θ r_t : ℝ}
    (hθ_cd : ContDiff ℝ (⊤ : ℕ∞) θ) (hθ_01 : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1) (hθ_1 : ∀ s ≥ 1, θ s = 1)
    (hKθ1 : 1 ≤ K_θ) (hθ1_bd : ∀ s, |deriv θ s| ≤ K_θ) (hθ2_bd : ∀ s, |deriv (deriv θ) s| ≤ K_θ)
    (hrt_pos : 0 < r_t) (hrt_le : r_t ≤ 1 / 16) :
    let η_rad : E' → ℝ := fun y => 1 - θ (((inner ℝ y y - 1) / r_t) ^ 2)
    let K_rad : ℝ := 1 + 256 * K_θ
    ContDiff ℝ 2 η_rad ∧
    (∀ y, |η_rad y| ≤ K_rad) ∧ (∀ y, ‖fderiv ℝ η_rad y‖ ≤ K_rad * r_t⁻¹) ∧
    (∀ y, ‖iteratedFDeriv ℝ 2 η_rad y‖ ≤ K_rad * r_t ^ (-2 : ℝ)) := by
  intro η_rad K_rad
  let q_r : E' → ℝ := fun y => ((inner ℝ y y - 1) / r_t) ^ 2
  have hqr_cd : ContDiff ℝ (⊤ : ℕ∞) q_r :=
    (((contDiff_id.inner ℝ contDiff_id).sub contDiff_const).div_const r_t).pow 2
  have hηr_cd : ContDiff ℝ 2 η_rad := (contDiff_const.sub (hθ_cd.comp hqr_cd)).of_le (by simp)
  have hq_ev0 : ∀ y : E', 1 < q_r y → η_rad =ᶠ[𝓝 y] fun _ => (0 : ℝ) := fun y hy =>
    Filter.eventually_of_mem ((isOpen_lt continuous_const hqr_cd.continuous).mem_nhds
      (show y ∈ {b : E' | (1 : ℝ) < q_r b} from hy)) fun z hz => by
      have hz' : 1 < q_r z := hz
      dsimp [η_rad]; rw [hθ_1 _ hz'.le, sub_self]
  have hq_d : ∀ y : E', q_r y ≤ 1 →
      ‖fderiv ℝ q_r y‖ ≤ 8 * r_t⁻¹ ∧ ‖iteratedFDeriv ℝ 2 q_r y‖ ≤ 64 * r_t ^ (-2 : ℝ) := fun y hy => by
    have hsq_le : |inner ℝ y y - 1| ≤ r_t := by
      have h1 : ((inner ℝ y y - 1) / r_t) ^ 2 ≤ 1 ^ 2 := by simpa [q_r] using hy
      have h2 : |(inner ℝ y y - 1) / r_t| ≤ 1 := by
        rw [← sq_abs] at h1; nlinarith [abs_nonneg ((inner ℝ y y - 1) / r_t)]
      rwa [abs_div, abs_of_pos hrt_pos, div_le_one hrt_pos] at h2
    have hny : ‖y‖ ≤ 2 := by
      rw [real_inner_self_eq_norm_sq] at hsq_le
      have : ‖y‖ ^ 2 ≤ 4 := by linarith [(abs_le.mp hsq_le).2]
      nlinarith [norm_nonneg y]
    have hfd : ∀ z : E', HasFDerivAt q_r ((4 * (inner ℝ z z - 1) / r_t ^ 2) • innerSL ℝ z) z := fun z => by
      have hs : HasFDerivAt (fun w : E' => (inner ℝ w w - 1) / r_t) ((2 / r_t) • innerSL ℝ z) z := by
        have h2 := ((hasFDerivAt_inner_self z).sub_const (1 : ℝ)).mul_const r_t⁻¹
        have hfn : (fun w : E' => (inner ℝ w w - 1) / r_t) = fun w => (inner ℝ w w - 1) * r_t⁻¹ :=
          funext fun w => div_eq_mul_inv _ _
        have hL : (2 / r_t) • innerSL ℝ z = r_t⁻¹ • ((2 : ℝ) • innerSL ℝ z) := by
          ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, div_eq_mul_inv]; ring
        rw [hfn, hL]; exact h2
      have hp := hs.pow 2
      have hL : (4 * (inner ℝ z z - 1) / r_t ^ 2) • innerSL ℝ z =
          ((2 : ℕ) • ((inner ℝ z z - 1) / r_t) ^ (2 - 1)) • ((2 / r_t) • innerSL ℝ z) := by
        ext v; simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_apply,
          innerSL_apply_apply, smul_eq_mul]; ring
      rw [hL]; exact hp
    refine ⟨?_, ?_⟩
    · rw [(hfd y).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (sq_pos_of_pos hrt_pos)]
      have hin : |inner ℝ y v| ≤ 2 * ‖v‖ :=
        (abs_real_inner_le_norm y v).trans (mul_le_mul_of_nonneg_right hny (norm_nonneg v))
      have h1 : 4 * |inner ℝ y y - 1| / r_t ^ 2 ≤ 4 * r_t⁻¹ := by
        rw [div_le_iff₀ (sq_pos_of_pos hrt_pos)]
        have : 4 * r_t⁻¹ * r_t ^ 2 = 4 * r_t := by field_simp [hrt_pos.ne']
        linarith
      calc 4 * |inner ℝ y y - 1| / r_t ^ 2 * |inner ℝ y v|
          ≤ (4 * r_t⁻¹) * (2 * ‖v‖) := mul_le_mul h1 hin (abs_nonneg _) (by positivity)
        _ = 8 * r_t⁻¹ * ‖v‖ := by ring
    · rw [norm_iteratedFDeriv_two_eq]
      have hfeq : fderiv ℝ q_r = (fun z : E' => 4 * (inner ℝ z z - 1) / r_t ^ 2) • (innerSL ℝ : E' → (E' →L[ℝ] ℝ)) :=
        funext fun z => (hfd z).fderiv
      have hsc : HasFDerivAt (fun z : E' => 4 * (inner ℝ z z - 1) / r_t ^ 2)
          ((8 / r_t ^ 2) • innerSL ℝ y) y := by
        have h2 := (((hasFDerivAt_inner_self y).sub_const (1 : ℝ)).const_mul 4).mul_const (r_t ^ 2)⁻¹
        have hfn : (fun z : E' => 4 * (inner ℝ z z - 1) / r_t ^ 2) =
            fun z => (4 * (inner ℝ z z - 1)) * (r_t ^ 2)⁻¹ := funext fun z => div_eq_mul_inv _ _
        have hL : (8 / r_t ^ 2) • innerSL ℝ y = (r_t ^ 2)⁻¹ • ((4 : ℝ) • ((2 : ℝ) • innerSL ℝ y)) := by
          ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, div_eq_mul_inv]; ring
        rw [hfn, hL]; exact h2
      have hsm := hsc.smul (innerSL ℝ : E' →L[ℝ] (E' →L[ℝ] ℝ)).hasFDerivAt
      rw [hfeq, hsm.fderiv]
      have hrm2 : r_t ^ (-2 : ℝ) = (r_t ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hrt_pos.le, Real.rpow_natCast]
      rw [hrm2]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      change |(4 * (inner ℝ y y - 1) / r_t ^ 2) * inner ℝ v w + ((8 / r_t ^ 2) * inner ℝ y v) * inner ℝ y w| ≤ _
      refine (abs_add_le _ _).trans ?_
      have h1 : |(4 * (inner ℝ y y - 1) / r_t ^ 2) * inner ℝ v w| ≤ 4 * (r_t ^ 2)⁻¹ * (‖v‖ * ‖w‖) := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (sq_pos_of_pos hrt_pos)]
        have : 4 * |inner ℝ y y - 1| / r_t ^ 2 ≤ 4 * (r_t ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        exact mul_le_mul this (abs_real_inner_le_norm v w) (abs_nonneg _) (by positivity)
      have h2 : |((8 / r_t ^ 2) * inner ℝ y v) * inner ℝ y w| ≤ 32 * (r_t ^ 2)⁻¹ * (‖v‖ * ‖w‖) := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (sq_pos_of_pos hrt_pos)]
        have hv : |inner ℝ y v| ≤ 2 * ‖v‖ := (abs_real_inner_le_norm y v).trans (mul_le_mul_of_nonneg_right hny (norm_nonneg v))
        have hw : |inner ℝ y w| ≤ 2 * ‖w‖ := (abs_real_inner_le_norm y w).trans (mul_le_mul_of_nonneg_right hny (norm_nonneg w))
        have hvw : |inner ℝ y v| * |inner ℝ y w| ≤ 4 * (‖v‖ * ‖w‖) := by
          calc _ ≤ (2 * ‖v‖) * (2 * ‖w‖) := mul_le_mul hv hw (abs_nonneg _) (by positivity)
            _ = 4 * (‖v‖ * ‖w‖) := by ring
        calc 8 / r_t ^ 2 * |inner ℝ y v| * |inner ℝ y w| = (8 * (r_t ^ 2)⁻¹) * (|inner ℝ y v| * |inner ℝ y w|) := by rw [div_eq_mul_inv]; ring
          _ ≤ (8 * (r_t ^ 2)⁻¹) * (4 * (‖v‖ * ‖w‖)) := mul_le_mul_of_nonneg_left hvw (by positivity)
          _ = 32 * (r_t ^ 2)⁻¹ * (‖v‖ * ‖w‖) := by ring
      linarith [show 0 ≤ (r_t ^ 2)⁻¹ * ‖v‖ * ‖w‖ by positivity]
  refine ⟨hηr_cd, fun y => by have := hθ_01 (q_r y); dsimp [η_rad, K_rad]; rw [abs_of_nonneg (by linarith)]; linarith,
    fun y => ?_, fun y => ?_⟩
  · by_cases hy : q_r y ≤ 1
    · have hfd : fderiv ℝ η_rad y = -(deriv θ (q_r y) • fderiv ℝ q_r y) := by
        have h1 := ((hθ_cd.differentiable (by simp) (q_r y)).hasDerivAt.comp_hasFDerivAt y
          (hqr_cd.differentiable (by simp) y).hasFDerivAt)
        have h2 := h1.neg.const_add (1 : ℝ)
        have hfn : η_rad = fun x => 1 + (-θ ∘ q_r) x := funext fun z => by
          dsimp [η_rad, q_r, Function.comp]; ring
        rw [hfn, h2.fderiv]
      rw [hfd, norm_neg, norm_smul, Real.norm_eq_abs]
      calc |deriv θ (q_r y)| * ‖fderiv ℝ q_r y‖ ≤ K_θ * (8 * r_t⁻¹) :=
            mul_le_mul (hθ1_bd _) (hq_d y hy).1 (norm_nonneg _) (by linarith)
        _ ≤ K_rad * r_t⁻¹ := by dsimp [K_rad]; nlinarith [inv_pos.mpr hrt_pos]
    · push Not at hy; rw [(hq_ev0 y hy).fderiv_eq, fderiv_const_apply (0 : ℝ), norm_zero]; positivity
  · by_cases hy : q_r y ≤ 1
    · have hd2 : iteratedFDeriv ℝ 2 η_rad y = -iteratedFDeriv ℝ 2 (θ ∘ q_r) y :=
        iteratedFDeriv_const_sub 1 ((hθ_cd.comp hqr_cd).contDiffAt.of_le (by simp))
      rw [hd2, norm_neg]
      refine (comp_two_norm_le (hθ_cd.contDiffAt.of_le (by simp)) (hqr_cd.contDiffAt.of_le (by simp))).trans ?_
      have hθ1' : ‖fderiv ℝ θ (q_r y)‖ ≤ K_θ := by rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]; exact hθ1_bd _
      have hθ2' : ‖iteratedFDeriv ℝ 2 θ (q_r y)‖ ≤ K_θ := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one, Real.norm_eq_abs]; exact hθ2_bd _
      have h1 : ‖iteratedFDeriv ℝ 2 θ (q_r y)‖ * ‖fderiv ℝ q_r y‖ ^ 2 ≤ K_θ * (8 * r_t⁻¹) ^ 2 :=
        mul_le_mul hθ2' (pow_le_pow_left₀ (norm_nonneg _) (hq_d y hy).1 2) (sq_nonneg _) (by linarith)
      have h2 : ‖fderiv ℝ θ (q_r y)‖ * ‖iteratedFDeriv ℝ 2 q_r y‖ ≤ K_θ * (64 * r_t ^ (-2 : ℝ)) :=
        mul_le_mul hθ1' (hq_d y hy).2 (norm_nonneg _) (by linarith)
      have hrt2 : (8 * r_t⁻¹) ^ 2 = 64 * r_t ^ (-2 : ℝ) := by
        rw [mul_pow, inv_pow, ← Real.rpow_natCast r_t 2, ← Real.rpow_neg hrt_pos.le]; norm_num
      rw [hrt2] at h1; dsimp [K_rad]; nlinarith [Real.rpow_pos_of_pos hrt_pos (-2 : ℝ)]
    · push Not at hy
      rw [(EventuallyEq.iteratedFDeriv ℝ (hq_ev0 y hy) 2).eq_of_nhds]
      have h0 : iteratedFDeriv ℝ 2 (fun _ : E' => (0 : ℝ)) y = 0 := by rw [iteratedFDeriv_succ_const]; rfl
      rw [h0, norm_zero]; positivity

private lemma pullback_chi_ext_bounds {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E']
    {ρ_ext : E' → ℝ} {C_rc : ℝ}
    (hCrc_pos : 0 < C_rc) (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ_ext)
    (hρ_01 : ∀ x, 0 ≤ ρ_ext x ∧ ρ_ext x ≤ 1)
    (hρ_d1 : ∀ x, ‖fderiv ℝ ρ_ext x‖ ≤ C_rc * (1 / 10 : ℝ)⁻¹)
    (hρ_d2 : ∀ x, ‖iteratedFDeriv ℝ 2 ρ_ext x‖ ≤ C_rc * (1 / 10 : ℝ) ^ (-2 : ℝ))
    (U : E' ≃ₗᵢ[ℝ] E') :
    let χ_ext : E' → ℝ := fun y => 1 - ρ_ext (U.symm y)
    let K_ext : ℝ := 1 + 100 * C_rc
    ContDiff ℝ 2 χ_ext ∧
    (∀ y, |χ_ext y| ≤ K_ext) ∧ (∀ y, ‖fderiv ℝ χ_ext y‖ ≤ K_ext) ∧ (∀ y, ‖iteratedFDeriv ℝ 2 χ_ext y‖ ≤ K_ext) := by
  intro χ_ext K_ext
  have hχe_cd : ContDiff ℝ 2 χ_ext := ((contDiff_const.sub hρ_cd).comp U.symm.toContinuousLinearMap.contDiff).of_le (by simp)
  have hcomp_d : ∀ (k : ℕ) (y : E'), ‖iteratedFDeriv ℝ k χ_ext y‖ ≤ ‖iteratedFDeriv ℝ k (fun x => 1 - ρ_ext x) (U.symm y)‖ := fun k y => by
    have hcd0 : ContDiff ℝ k (fun x => 1 - ρ_ext x) := (contDiff_const.sub hρ_cd).of_le (by simp)
    change ‖iteratedFDeriv ℝ k ((fun x => 1 - ρ_ext x) ∘ U.symm.toContinuousLinearMap) y‖ ≤ _
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right U.symm.toContinuousLinearMap hcd0 y le_rfl]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    calc _ ≤ ‖iteratedFDeriv ℝ k (fun x => 1 - ρ_ext x) (U.symm y)‖ * ∏ i, ‖U.symm (m i)‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ = _ := by simp only [LinearIsometryEquiv.norm_map]
  refine ⟨hχe_cd, fun y => by have := hρ_01 (U.symm y); dsimp [χ_ext, K_ext]; rw [abs_of_nonneg (by linarith)]; linarith,
    fun y => by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      refine (hcomp_d 1 y).trans ?_
      rw [norm_iteratedFDeriv_one (𝕜 := ℝ)]
      have hfd : fderiv ℝ (fun x => 1 - ρ_ext x) (U.symm y) = -fderiv ℝ ρ_ext (U.symm y) := by
        have h1 := ((hasFDerivAt_const (1 : ℝ) (U.symm y)).sub
          (hρ_cd.differentiable (by simp) (U.symm y)).hasFDerivAt).fderiv
        rw [zero_sub] at h1; exact h1
      rw [hfd, norm_neg]; refine (hρ_d1 (U.symm y)).trans ?_
      rw [show (1 / 10 : ℝ)⁻¹ = 10 by norm_num]; dsimp [K_ext]; linarith,
    fun y => (hcomp_d 2 y).trans (by
      rw [iteratedFDeriv_const_sub 1 (hρ_cd.contDiffAt.of_le (by simp)), norm_neg]
      refine (hρ_d2 (U.symm y)).trans ?_
      rw [show (1 / 10 : ℝ) ^ (-2 : ℝ) = 100 by norm_num]; dsimp [K_ext]; linarith)⟩

private lemma pullback_phi_bounds {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ E']
    {f : E' → F'} {φ : F' → ℝ} {y : E'} {U : E' ≃ₗᵢ[ℝ] E'}
    {R t M_i M_φ : ℝ} (hR : 0 < R) (ht : 0 < t) (hMi1 : 1 ≤ M_i) (hMφ : 0 ≤ M_φ)
    (hf_cd : ContDiffAt ℝ 2 f (U.symm y)) (hf1 : ‖iteratedFDeriv ℝ 1 f (U.symm y)‖ ≤ M_i)
    (hf2 : ‖iteratedFDeriv ℝ 2 f (U.symm y)‖ ≤ M_i)
    (hφ_cd : ContDiff ℝ 2 φ)
    (hφ0 : ∀ u, |φ u| ≤ M_φ) (hφ1 : ∀ u, ‖fderiv ℝ φ u‖ ≤ M_φ * t⁻¹)
    (hφ2 : ∀ u, ‖iteratedFDeriv ℝ 2 φ u‖ ≤ M_φ * t ^ (-2 : ℝ))
    (hrt_le : t / R ≤ 1 / 16) :
    let r_t := t / R
    let Φ : E' → ℝ := fun z => φ (R • f (U.symm z))
    |Φ y| ≤ M_φ ∧ ‖fderiv ℝ Φ y‖ ≤ M_i * M_φ * r_t⁻¹ ∧
    ‖iteratedFDeriv ℝ 2 Φ y‖ ≤ 2 * M_i ^ 2 * M_φ * r_t ^ (-2 : ℝ) := by
  intro r_t Φ
  have hrt_pos : 0 < r_t := div_pos ht hR
  have hrt_inv_ge1 : (1 : ℝ) ≤ r_t⁻¹ := by rw [one_le_inv₀ hrt_pos]; linarith
  let g : E' → F' := fun z => f (U.symm z)
  have hg_cd : ContDiffAt ℝ 2 g y := hf_cd.comp y U.symm.toContinuousLinearMap.contDiff.contDiffAt
  have hUn : ‖U.symm.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact (U.symm.norm_map v).le
  have hg1 : ‖fderiv ℝ g y‖ ≤ M_i := by
    have hfd : fderiv ℝ g y = (fderiv ℝ f (U.symm y)).comp U.symm.toContinuousLinearMap :=
      ((hf_cd.differentiableAt (by norm_num)).hasFDerivAt.comp y U.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [hfd]
    calc _ ≤ ‖fderiv ℝ f (U.symm y)‖ * ‖U.symm.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_i * 1 := by
          rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
          exact mul_le_mul hf1 hUn (norm_nonneg _) (by linarith)
      _ = M_i := mul_one M_i
  have hg2 : ‖iteratedFDeriv ℝ 2 g y‖ ≤ M_i := by
    rw [norm_iteratedFDeriv_two_eq]
    have hfd_f_diff : DifferentiableAt ℝ (fderiv ℝ f) (U.symm y) :=
      (hf_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hfd_ev : fderiv ℝ g =ᶠ[𝓝 y] fun z => (fderiv ℝ f (U.symm z)).comp U.symm.toContinuousLinearMap := by
      have hev_f : ∀ᶠ w in 𝓝 (U.symm y), ContDiffAt ℝ 2 f w := hf_cd.eventually (by simp)
      filter_upwards [U.symm.continuous.continuousAt.eventually hev_f] with z hz
      exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z U.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [hfd_ev.fderiv_eq]
    let compR : (E' →L[ℝ] F') →L[ℝ] (E' →L[ℝ] F') :=
      (ContinuousLinearMap.compL ℝ E' E' F').flip U.symm.toContinuousLinearMap
    have hcompR_norm : ‖compR‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      change ‖L.comp U.symm.toContinuousLinearMap‖ ≤ 1 * ‖L‖
      rw [one_mul]
      exact (L.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg L) hUn)
    have hcomp_fd : HasFDerivAt (fun z => (fderiv ℝ f (U.symm z)).comp U.symm.toContinuousLinearMap)
        (compR.comp ((fderiv ℝ (fderiv ℝ f) (U.symm y)).comp U.symm.toContinuousLinearMap)) y :=
      compR.hasFDerivAt.comp y (hfd_f_diff.hasFDerivAt.comp y U.symm.toContinuousLinearMap.hasFDerivAt)
    rw [hcomp_fd.fderiv]
    have h1 := compR.opNorm_comp_le ((fderiv ℝ (fderiv ℝ f) (U.symm y)).comp U.symm.toContinuousLinearMap)
    have h2 := (fderiv ℝ (fderiv ℝ f) (U.symm y)).opNorm_comp_le U.symm.toContinuousLinearMap
    have hf2' : ‖fderiv ℝ (fderiv ℝ f) (U.symm y)‖ ≤ M_i := by
      rwa [← norm_iteratedFDeriv_two_eq]
    calc ‖compR.comp ((fderiv ℝ (fderiv ℝ f) (U.symm y)).comp U.symm.toContinuousLinearMap)‖
        ≤ 1 * (‖fderiv ℝ (fderiv ℝ f) (U.symm y)‖ * 1) :=
          h1.trans (mul_le_mul hcompR_norm (h2.trans (mul_le_mul_of_nonneg_left hUn (norm_nonneg _)))
            (norm_nonneg _) zero_le_one)
      _ ≤ M_i := by linarith
  have hRg1 : ‖fderiv ℝ (fun z => R • g z) y‖ ≤ R * M_i := by
    change ‖fderiv ℝ (R • g) y‖ ≤ R * M_i
    rw [((hg_cd.differentiableAt (by norm_num)).hasFDerivAt.const_smul R).fderiv,
      norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hg1 hR.le
  have hRg2 : ‖iteratedFDeriv ℝ 2 (fun z => R • g z) y‖ ≤ R * M_i := by
    change ‖iteratedFDeriv ℝ 2 (R • g) y‖ ≤ R * M_i
    rw [iteratedFDeriv_const_smul_apply (f := g) (a := R) (x := y) (i := 2) hg_cd,
      norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hg2 hR.le
  have hinv_rt : t⁻¹ * R = r_t⁻¹ := by dsimp [r_t]; field_simp [ht.ne', hR.ne']
  have hm2_rt : t ^ (-2 : ℝ) * R ^ 2 = r_t ^ (-2 : ℝ) := by
    dsimp [r_t]
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg ht.le, Real.rpow_neg (div_pos ht hR).le,
      Real.rpow_natCast, Real.rpow_natCast, div_pow, inv_div]; ring
  refine ⟨hφ0 _, ?_, ?_⟩
  · have hfd : fderiv ℝ Φ y = (fderiv ℝ φ (R • g y)).comp (fderiv ℝ (fun z => R • g z) y) :=
      ((hφ_cd.differentiable (by norm_num) _).hasFDerivAt.comp y
        ((hg_cd.const_smul R).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [hfd]
    calc _ ≤ ‖fderiv ℝ φ (R • g y)‖ * ‖fderiv ℝ (fun z => R • g z) y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (M_φ * t⁻¹) * (R * M_i) := mul_le_mul (hφ1 _) hRg1 (norm_nonneg _) (by positivity)
      _ = M_i * M_φ * (t⁻¹ * R) := by ring
      _ = M_i * M_φ * r_t⁻¹ := by rw [hinv_rt]
  · change ‖iteratedFDeriv ℝ 2 (φ ∘ fun z => R • g z) y‖ ≤ _
    refine (comp_two_norm_le (g := φ) (f := fun z => R • g z) (hφ_cd.contDiffAt (x := R • g y)) (hg_cd.const_smul R)).trans ?_
    have h1 : ‖iteratedFDeriv ℝ 2 φ (R • g y)‖ * ‖fderiv ℝ (fun z => R • g z) y‖ ^ 2 ≤
        (M_φ * t ^ (-2 : ℝ)) * (R * M_i) ^ 2 :=
      mul_le_mul (hφ2 _) (pow_le_pow_left₀ (norm_nonneg _) hRg1 2) (sq_nonneg _) (by positivity)
    have h2 : ‖fderiv ℝ φ (R • g y)‖ * ‖iteratedFDeriv ℝ 2 (fun z => R • g z) y‖ ≤ (M_φ * t⁻¹) * (R * M_i) :=
      mul_le_mul (hφ1 _) hRg2 (norm_nonneg _) (by positivity)
    have h1' : (M_φ * t ^ (-2 : ℝ)) * (R * M_i) ^ 2 = M_i ^ 2 * M_φ * r_t ^ (-2 : ℝ) := by
      rw [mul_pow, ← hm2_rt]; ring
    have h2' : (M_φ * t⁻¹) * (R * M_i) = M_i * M_φ * r_t⁻¹ := by rw [← hinv_rt]; ring
    have hrt_le_m2 : r_t⁻¹ ≤ r_t ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hrt_pos.le, Real.rpow_natCast, ← inv_pow]; nlinarith
    have hMi_sq : M_i ≤ M_i ^ 2 := by nlinarith
    have hle2 : M_i * M_φ * r_t⁻¹ ≤ M_i ^ 2 * M_φ * r_t ^ (-2 : ℝ) := by
      calc M_i * M_φ * r_t⁻¹ = M_φ * (M_i * r_t⁻¹) := by ring
        _ ≤ M_φ * (M_i ^ 2 * r_t ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hMi_sq hrt_le_m2 (by positivity) (by positivity)) hMφ
        _ = M_i ^ 2 * M_φ * r_t ^ (-2 : ℝ) := by ring
    linarith

/-- Pullback of any `C^2` flat cutoff `φ` at scale `t` to `E d` with radial localization `η_rad`
(`|‖y‖^2 - 1| < t/R`) and hemisphere cutoff `χ_ext` (`‖U.symm y - e0‖ < 1/5`), yielding a globally `C^2`
function on `E d` with uniform `O(M_φ * (t / R)^(-k))` derivative bounds. -/
lemma exists_pullback_cutoff_data (d : ℕ) (hd : 2 ≤ d) :
    ∃ (θ : ℝ → ℝ) (C_pb : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ s, 0 ≤ θ s ∧ θ s ≤ 1) ∧
      (∀ s ≤ 0, θ s = 0) ∧ (∀ s ≥ 1, θ s = 1) ∧
      (∀ s, |deriv θ s| ≤ C_pb) ∧ (∀ s, |deriv (deriv θ) s| ≤ C_pb) ∧
      1 ≤ C_pb ∧
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R t M_φ : ℝ}, 0 < R → 0 < t → t ≤ R / 16 → 0 ≤ M_φ →
        ∀ {φ : Ed d → ℝ}, ContDiff ℝ 2 φ →
          (∀ u : Ed d, |φ u| ≤ M_φ) →
          (∀ u : Ed d, ‖fderiv ℝ φ u‖ ≤ M_φ * t⁻¹) →
          (∀ u : Ed d, ‖iteratedFDeriv ℝ 2 φ u‖ ≤ M_φ * t ^ (-2 : ℝ)) →
          let r_t : ℝ := t / R
          let χ_ext : E d → ℝ := fun y =>
            1 - θ ((inner ℝ (U.symm y - (e0 d).1) (U.symm y - (e0 d).1) - (1 / 10 : ℝ) ^ 2) / (3 * (1 / 10 : ℝ) ^ 2))
          let η_rad : E d → ℝ := fun y => 1 - θ (((inner ℝ y y - 1) / r_t) ^ 2)
          let χ : E d → ℝ := fun y =>
            if ‖U.symm y - (e0 d).1‖ < 1 / 4 then χ_ext y * η_rad y * φ (R • eaChart0Inv d hd (U.symm y)) else 0
          ContDiff ℝ 2 χ ∧
          (∀ ζ : Sphere d, ‖U.symm ζ.1 - (e0 d).1‖ ≤ 1 / 10 → χ ζ.1 = φ (R • eaChart0Inv d hd (U.symm ζ.1))) ∧
          (∀ y : E d, ‖y‖ ≤ 3 / 4 → χ y = 0) ∧
          (∀ y : E d, χ y ≠ 0 → ‖U.symm y - (e0 d).1‖ < 1 / 5 ∧ |‖y‖ ^ 2 - 1| < r_t ∧
            φ (R • eaChart0Inv d hd (U.symm y)) ≠ 0) ∧
          (∀ y : E d, |χ y| ≤ C_pb * M_φ) ∧
          (∀ y : E d, ‖fderiv ℝ χ y‖ ≤ C_pb * M_φ * r_t⁻¹) ∧
          (∀ y : E d, ‖iteratedFDeriv ℝ 2 χ y‖ ≤ C_pb * M_φ * r_t ^ (-2 : ℝ)) := by
  obtain ⟨θ, C_rc, hθ_cd, hθ_01, hθ_0, hθ_1, hCrc_pos, hrad⟩ := radial_step_deriv_bounds d
  obtain ⟨Ci1, hCi1_pos, hCi1⟩ := eaChart0Inv_iteratedFDeriv_bound d hd 1
  obtain ⟨Ci2, hCi2_pos, hCi2⟩ := eaChart0Inv_iteratedFDeriv_bound d hd 2
  -- Uniform `C^2` bounds on `θ` (`θ'`, `θ''` supported on `[0, 1]`)
  have hθ_d_bd : ∃ K_θ ≥ 1, (∀ s, |deriv θ s| ≤ K_θ) ∧ (∀ s, |deriv (deriv θ) s| ≤ K_θ) := by
    have hcd2 : ContDiff ℝ 2 θ := hθ_cd.of_le (by simp)
    have hcd1_d : ContDiff ℝ 1 (deriv θ) := (contDiff_succ_iff_deriv.mp hcd2).2.2
    obtain ⟨b1, hb1⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 2) |>.exists_bound_of_continuousOn
      (hcd2.continuous_deriv (by norm_num)).continuousOn
    obtain ⟨b2, hb2⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 2) |>.exists_bound_of_continuousOn
      (hcd1_d.continuous_deriv le_rfl).continuousOn
    let K_θ : ℝ := max 1 (max b1 b2)
    have h0_ev : ∀ s < 0, θ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := fun s hs =>
      Filter.eventually_of_mem (Iio_mem_nhds hs) fun u hu => hθ_0 u hu.le
    have h1_ev : ∀ s > 1, θ =ᶠ[𝓝 s] fun _ => (1 : ℝ) := fun s hs =>
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun u hu => hθ_1 u hu.le
    refine ⟨K_θ, le_max_left _ _, fun s => ?_, fun s => ?_⟩
    · by_cases hs : s ∈ Icc (-1 : ℝ) 2
      · simpa only [Real.norm_eq_abs] using (hb1 s hs).trans (le_trans (le_max_left _ _) (le_max_right _ _))
      · by_cases hlt : s < 0
        · rw [(h0_ev s hlt).deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
        · push Not at hlt
          have hgt : 1 < s := by simp only [mem_Icc, not_and_or, not_le] at hs; rcases hs with h | h <;> linarith
          rw [(h1_ev s hgt).deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
    · by_cases hs : s ∈ Icc (-1 : ℝ) 2
      · simpa only [Real.norm_eq_abs] using (hb2 s hs).trans (le_trans (le_max_right _ _) (le_max_right _ _))
      · by_cases hlt : s < 0
        · have hev : deriv θ =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u hu => by rw [(h0_ev u hu).deriv_eq, deriv_const]
          rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
        · push Not at hlt
          have hgt : 1 < s := by simp only [mem_Icc, not_and_or, not_le] at hs; rcases hs with h | h <;> linarith
          have hev : deriv θ =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u hu => by rw [(h1_ev u hu).deriv_eq, deriv_const]
          rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  obtain ⟨K_θ, hKθ1, hθ1_bd, hθ2_bd⟩ := hθ_d_bd
  let M_i : ℝ := max 1 (max Ci1 Ci2)
  have hMi1 : 1 ≤ M_i := le_max_left _ _
  have hCi1_le : Ci1 ≤ M_i := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCi2_le : Ci2 ≤ M_i := le_trans (le_max_right _ _) (le_max_right _ _)
  let K_ext : ℝ := 1 + 100 * C_rc
  let K_rad : ℝ := 1 + 256 * K_θ
  let C_pb : ℝ := max K_θ (16 * K_ext * K_rad * (2 * M_i ^ 2))
  refine ⟨θ, C_pb, hθ_cd, hθ_01, hθ_0, hθ_1,
    fun s => (hθ1_bd s).trans (le_max_left _ _),
    fun s => (hθ2_bd s).trans (le_max_left _ _),
    le_trans hKθ1 (le_max_left _ _), fun U {R t M_φ} hR ht htR hMφ {φ} hφ_cd hφ0 hφ1 hφ2 => ?_⟩
  dsimp only
  let r_t : ℝ := t / R
  have hrt_pos : 0 < r_t := div_pos ht hR
  have hrt_le : r_t ≤ 1 / 16 := (div_le_iff₀ hR).mpr (by linarith)
  have hrt_inv_ge1 : (1 : ℝ) ≤ r_t⁻¹ := by rw [one_le_inv₀ hrt_pos]; linarith
  have hrt_m2_ge1 : (1 : ℝ) ≤ r_t ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hrt_pos.le, Real.rpow_natCast, ← inv_pow]; nlinarith
  let ρ_ext : E d → ℝ := fun x =>
    θ ((inner ℝ (x - (e0 d).1) (x - (e0 d).1) - (1 / 10 : ℝ) ^ 2) / (3 * (1 / 10 : ℝ) ^ 2))
  obtain ⟨hρ_cd, hρ_01, hρ_0, hρ_1, hρ_d1, hρ_d2⟩ := hrad (e0 d).1 (r := 1 / 10) (by norm_num)
  let χ_ext : E d → ℝ := fun y => 1 - ρ_ext (U.symm y)
  let η_rad : E d → ℝ := fun y => 1 - θ (((inner ℝ y y - 1) / r_t) ^ 2)
  let g : E d → Ed d := fun y => eaChart0Inv d hd (U.symm y)
  let χ : E d → ℝ := fun y => if ‖U.symm y - (e0 d).1‖ < 1 / 4 then χ_ext y * η_rad y * φ (R • g y) else 0
  obtain ⟨hχe_cd, hχe0, hχe1, hχe2⟩ := pullback_chi_ext_bounds hCrc_pos hρ_cd hρ_01 hρ_d1 hρ_d2 U
  have hχe_bd : (∀ y, |χ_ext y| ≤ K_ext) ∧ (∀ y, ‖fderiv ℝ χ_ext y‖ ≤ K_ext) ∧ (∀ y, ‖iteratedFDeriv ℝ 2 χ_ext y‖ ≤ K_ext) :=
    ⟨hχe0, hχe1, hχe2⟩
  obtain ⟨hηr_cd, hηr0, hηr1, hηr2⟩ :=
    pullback_eta_rad_bounds (E' := E d) hθ_cd hθ_01 hθ_1 hKθ1 hθ1_bd hθ2_bd hrt_pos hrt_le
  have hηr_bd : (∀ y, |η_rad y| ≤ K_rad) ∧ (∀ y, ‖fderiv ℝ η_rad y‖ ≤ K_rad * r_t⁻¹) ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 η_rad y‖ ≤ K_rad * r_t ^ (-2 : ℝ)) := ⟨hηr0, hηr1, hηr2⟩
  -- Local smoothness and bounds of `Φ(y) = φ (R • g y)` on `V_in = {y | ‖U.symm y - e0‖ < 1/4}`
  let V_in : Set (E d) := {y : E d | ‖U.symm y - (e0 d).1‖ < 1 / 4}
  have hVin_open : IsOpen V_in := isOpen_lt ((U.symm.continuous.sub continuous_const).norm) continuous_const
  have hg_cdAt : ∀ y ∈ V_in, ContDiffAt ℝ 2 g y := fun y hy => by
    have hy' : ‖U.symm y - (e0 d).1‖ < 1 / 4 := hy
    have h0 : 0 < (U.symm y).ofLp 0 := by
      have h1 := PiLp.norm_apply_le (U.symm y - (e0 d).1) (0 : Fin (d + 1))
      have he0 : ((e0 d).1).ofLp 0 = 1 := by simp [e0, EuclideanSpace.single]
      rw [PiLp.sub_apply, he0, Real.norm_eq_abs] at h1; linarith [(abs_le.mp (h1.trans hy'.le)).1]
    have hopen : IsOpen {x : E d | 0 < x.ofLp 0} := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    exact (((eaChart0Inv_contDiffOn d hd).contDiffAt (hopen.mem_nhds h0)).comp y
      U.symm.toContinuousLinearMap.contDiff.contDiffAt).of_le (by simp)
  let Φ : E d → ℝ := fun y => φ (R • g y)
  have hΦ_cdAt : ∀ y ∈ V_in, ContDiffAt ℝ 2 Φ y := fun y hy =>
    hφ_cd.contDiffAt.comp y ((hg_cdAt y hy).const_smul R)
  have hχ_in : ∀ y ∈ V_in, χ =ᶠ[𝓝 y] fun z => (χ_ext z * η_rad z) * Φ z := fun y hy =>
    Filter.eventually_of_mem (hVin_open.mem_nhds hy) fun z hz => by
      have hz' : ‖U.symm z - (e0 d).1‖ < 1 / 4 := hz
      dsimp [χ, Φ]; simp only [hz', ↓reduceIte]
  have hχ_out : ∀ y : E d, 1 / 5 < ‖U.symm y - (e0 d).1‖ → χ =ᶠ[𝓝 y] 0 := fun y hy =>
    Filter.eventually_of_mem
      ((isOpen_lt (continuous_const (y := (1 / 5 : ℝ)))
        ((U.symm.continuous.sub (continuous_const (y := (e0 d).1))).norm)).mem_nhds
        (show y ∈ {b : E d | (1 / 5 : ℝ) < ‖U.symm b - (e0 d).1‖} from hy)) fun z hz => by
      have hz' : (1 / 5 : ℝ) < ‖U.symm z - (e0 d).1‖ := hz
      dsimp [χ]; split_ifs
      · have h0 : χ_ext z = 0 := by
          change 1 - (fun y => θ ((inner ℝ (y - (e0 d).1) (y - (e0 d).1) - (1 / 10 : ℝ) ^ 2) / (3 * (1 / 10 : ℝ) ^ 2))) (U.symm z) = 0
          rw [hρ_1 (U.symm z) (by linarith), sub_self]
        rw [h0, zero_mul, zero_mul]
      · rfl
  have hχ_cd : ContDiff ℝ 2 χ := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ V_in
    · exact ((hχe_cd.contDiffAt.mul hηr_cd.contDiffAt).mul (hΦ_cdAt y hy)).congr_of_eventuallyEq (hχ_in y hy)
    · have hge : 1 / 4 ≤ ‖U.symm y - (e0 d).1‖ := not_lt.mp hy
      exact contDiffAt_const.congr_of_eventuallyEq (hχ_out y (by linarith))
  -- Bounds on `Φ` at `y ∈ V_in`
  have hΦ_bd : ∀ y ∈ V_in, |Φ y| ≤ M_φ ∧ ‖fderiv ℝ Φ y‖ ≤ M_i * M_φ * r_t⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 Φ y‖ ≤ 2 * M_i ^ 2 * M_φ * r_t ^ (-2 : ℝ) := fun y hy => by
    have hy' : ‖U.symm y - (e0 d).1‖ < 1 / 4 := hy
    have hUy_mem : U.symm y ∈ Metric.closedBall (EuclideanSpace.single 0 1) (1 / 4) := by
      simpa [Metric.mem_closedBall, dist_eq_norm, e0] using hy'.le
    have h0_pos : 0 < (U.symm y).ofLp 0 := by
      have h1 := PiLp.norm_apply_le (U.symm y - (e0 d).1) (0 : Fin (d + 1))
      have he0 : ((e0 d).1).ofLp 0 = 1 := by simp [e0, EuclideanSpace.single]
      rw [PiLp.sub_apply, he0, Real.norm_eq_abs] at h1; linarith [(abs_le.mp (h1.trans hy'.le)).1]
    have hci_cd : ContDiffAt ℝ 2 (eaChart0Inv d hd) (U.symm y) :=
      ((eaChart0Inv_contDiffOn d hd).contDiffAt
        ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds h0_pos)).of_le (by simp)
    exact pullback_phi_bounds hR ht hMi1 hMφ hci_cd ((hCi1 _ hUy_mem).trans hCi1_le)
      ((hCi2 _ hUy_mem).trans hCi2_le) hφ_cd hφ0 hφ1 hφ2 hrt_le
  -- Combine `χ_ext * η_rad` and `Φ` via `mul_C2_bound` + `norm_iteratedFDerivWithin_smul_le`
  have hprod_e := mul_C2_bound hχe_cd hηr_cd (Bf := K_ext) (Bg := K_rad) (r := r_t)
    (by positivity) (by positivity) hrt_pos hχe_bd.1
    (fun y => (hχe_bd.2.1 y).trans (le_mul_of_one_le_right (by positivity) hrt_inv_ge1))
    (fun y => (hχe_bd.2.2 y).trans (le_mul_of_one_le_right (by positivity) hrt_m2_ge1))
    hηr_bd.1 hηr_bd.2.1 hηr_bd.2.2
  have hχ_bd : ∀ y : E d, |χ y| ≤ C_pb * M_φ ∧ ‖fderiv ℝ χ y‖ ≤ C_pb * M_φ * r_t⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 χ y‖ ≤ C_pb * M_φ * r_t ^ (-2 : ℝ) := fun y => by
    by_cases hy : y ∈ V_in
    · obtain ⟨h0, h1, h2⟩ := hΦ_bd y hy
      have hev := hχ_in y hy
      have hΦ_on : ContDiffOn ℝ 2 Φ V_in := fun z hz => (hΦ_cdAt z hz).contDiffWithinAt
      have hmul : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k χ y‖ ≤
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z => χ_ext z * η_rad z) y‖ *
            ‖iteratedFDeriv ℝ (k - i) Φ y‖ := fun k hk => by
        rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
        have h := norm_iteratedFDerivWithin_smul_le (hχe_cd.mul hηr_cd).contDiffOn hΦ_on
          hVin_open.uniqueDiffOn hy (n := k) (by exact_mod_cast hk)
        have hopen : ∀ (n : ℕ) (f' : E d → ℝ), iteratedFDerivWithin ℝ n f' V_in y = iteratedFDeriv ℝ n f' y :=
          fun n f' => iteratedFDerivWithin_of_isOpen n hVin_open hy
        simpa only [hopen, smul_eq_mul] using h
      have hC_ge : 16 * K_ext * K_rad * (2 * M_i ^ 2) ≤ C_pb := le_max_right _ _
      have hrt2 : r_t⁻¹ * r_t⁻¹ = r_t ^ (-2 : ℝ) := by
        rw [show r_t⁻¹ * r_t⁻¹ = (r_t ^ 2)⁻¹ by field_simp [hrt_pos.ne'], ← Real.rpow_natCast r_t 2, ← Real.rpow_neg hrt_pos.le]; norm_num
      have hMi_le : M_i ≤ 2 * M_i ^ 2 := by nlinarith
      have h1_le : (1 : ℝ) ≤ 2 * M_i ^ 2 := by nlinarith
      have hKER_nn : 0 ≤ 4 * (K_ext * K_rad) := by positivity
      refine ⟨?_, ?_, ?_⟩
      · rw [hev.eq_of_nhds, abs_mul]
        calc |χ_ext y * η_rad y| * |Φ y| ≤ (4 * (K_ext * K_rad)) * M_φ := mul_le_mul (hprod_e.1 y) h0 (abs_nonneg _) hKER_nn
          _ ≤ (16 * K_ext * K_rad * (2 * M_i ^ 2)) * M_φ := by nlinarith [mul_nonneg hKER_nn hMφ]
          _ ≤ C_pb * M_φ := mul_le_mul_of_nonneg_right hC_ge hMφ
      · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        refine (hmul 1 (by omega)).trans ?_
        have hpe0 : |χ_ext y * η_rad y| ≤ 4 * (K_ext * K_rad) := hprod_e.1 y
        have hpe1 : ‖fderiv ℝ (fun z => χ_ext z * η_rad z) y‖ ≤ 4 * (K_ext * K_rad) * r_t⁻¹ := hprod_e.2.1 y
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self,
          Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_eq_abs]
        have hΦ0 : ‖iteratedFDeriv ℝ (1 - 1) Φ y‖ = |Φ y| := by
          rw [Nat.sub_self, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        rw [hΦ0]
        have ha := mul_le_mul hpe0 h1 (norm_nonneg _) hKER_nn
        have hb := mul_le_mul hpe1 h0 (abs_nonneg _) (by positivity)
        have hsum : (4 * (K_ext * K_rad)) * (M_i * M_φ * r_t⁻¹) + (4 * (K_ext * K_rad)) * r_t⁻¹ * M_φ ≤
            (16 * K_ext * K_rad * (2 * M_i ^ 2)) * M_φ * r_t⁻¹ := by
          have hfac : (4 * (K_ext * K_rad)) * (M_i * M_φ * r_t⁻¹) + (4 * (K_ext * K_rad)) * r_t⁻¹ * M_φ =
              (4 * (K_ext * K_rad)) * (M_i + 1) * (M_φ * r_t⁻¹) := by ring
          rw [hfac]
          have hM1 : M_i + 1 ≤ 4 * (2 * M_i ^ 2) := by linarith only [hMi_le, h1_le]
          have h12 : (4 * (K_ext * K_rad)) * (M_i + 1) ≤ (4 * (K_ext * K_rad)) * (4 * (2 * M_i ^ 2)) :=
            mul_le_mul_of_nonneg_left hM1 hKER_nn
          have h13 := mul_le_mul_of_nonneg_right h12 (show 0 ≤ M_φ * r_t⁻¹ by positivity)
          linarith only [h13]
        exact le_trans (by linarith only [ha, hb, hsum])
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hMφ) (inv_nonneg.mpr hrt_pos.le))
      · refine (hmul 2 le_rfl).trans ?_
        have hpe0 : |χ_ext y * η_rad y| ≤ 4 * (K_ext * K_rad) := hprod_e.1 y
        have hpe1 : ‖fderiv ℝ (fun z => χ_ext z * η_rad z) y‖ ≤ 4 * (K_ext * K_rad) * r_t⁻¹ := hprod_e.2.1 y
        have hpe2 : ‖iteratedFDeriv ℝ 2 (fun z => χ_ext z * η_rad z) y‖ ≤ 4 * (K_ext * K_rad) * r_t ^ (-2 : ℝ) := hprod_e.2.2 y
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self,
          Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          show Nat.choose 2 1 = 2 by rfl, Nat.cast_ofNat,
          norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_eq_abs]
        have hΦ1 : ‖iteratedFDeriv ℝ (2 - 1) Φ y‖ = ‖fderiv ℝ Φ y‖ := by
          change ‖iteratedFDeriv ℝ 1 Φ y‖ = _; exact norm_iteratedFDeriv_one (𝕜 := ℝ) (f := Φ) (x := y)
        have hΦ0 : ‖iteratedFDeriv ℝ (2 - 2) Φ y‖ = |Φ y| := by
          rw [Nat.sub_self, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        rw [hΦ1, hΦ0]
        have ha := mul_le_mul hpe0 h2 (norm_nonneg _) hKER_nn
        have hb := mul_le_mul hpe1 h1 (norm_nonneg _) (by positivity)
        have hc := mul_le_mul hpe2 h0 (abs_nonneg _) (by positivity)
        have hsum : (4 * (K_ext * K_rad)) * (2 * M_i ^ 2 * M_φ * r_t ^ (-2 : ℝ)) +
            2 * ((4 * (K_ext * K_rad)) * r_t⁻¹) * (M_i * M_φ * r_t⁻¹) +
            (4 * (K_ext * K_rad)) * r_t ^ (-2 : ℝ) * M_φ ≤
            (16 * K_ext * K_rad * (2 * M_i ^ 2)) * M_φ * r_t ^ (-2 : ℝ) := by
          have hb_eq : 2 * ((4 * (K_ext * K_rad)) * r_t⁻¹) * (M_i * M_φ * r_t⁻¹) =
              (4 * (K_ext * K_rad)) * (2 * M_i) * (M_φ * r_t ^ (-2 : ℝ)) := by rw [← hrt2]; ring
          rw [hb_eq]
          have hfac : (4 * (K_ext * K_rad)) * (2 * M_i ^ 2 * M_φ * r_t ^ (-2 : ℝ)) +
              (4 * (K_ext * K_rad)) * (2 * M_i) * (M_φ * r_t ^ (-2 : ℝ)) +
              (4 * (K_ext * K_rad)) * r_t ^ (-2 : ℝ) * M_φ =
              (4 * (K_ext * K_rad)) * (2 * M_i ^ 2 + 2 * M_i + 1) * (M_φ * r_t ^ (-2 : ℝ)) := by ring
          rw [hfac]
          have hM2 : 2 * M_i ^ 2 + 2 * M_i + 1 ≤ 4 * (2 * M_i ^ 2) := by linarith only [hMi_le, h1_le]
          have h12 : (4 * (K_ext * K_rad)) * (2 * M_i ^ 2 + 2 * M_i + 1) ≤ (4 * (K_ext * K_rad)) * (4 * (2 * M_i ^ 2)) :=
            mul_le_mul_of_nonneg_left hM2 hKER_nn
          have h13 := mul_le_mul_of_nonneg_right h12 (show 0 ≤ M_φ * r_t ^ (-2 : ℝ) by positivity)
          linarith only [h13]
        exact le_trans (by linarith only [ha, hb, hc, hsum])
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hMφ) (Real.rpow_nonneg hrt_pos.le _))
    · have hge : 1 / 4 ≤ ‖U.symm y - (e0 d).1‖ := not_lt.mp hy
      have hev := hχ_out y (by linarith)
      refine ⟨by rw [hev.eq_of_nhds, Pi.zero_apply, abs_zero]; positivity,
        by rw [hev.fderiv_eq]
           change ‖fderiv ℝ (fun _ : E d => (0 : ℝ)) y‖ ≤ _
           rw [fderiv_const_apply (0 : ℝ), norm_zero]; positivity,
        by rw [(EventuallyEq.iteratedFDeriv ℝ hev 2).eq_of_nhds]
           have h0 : iteratedFDeriv ℝ 2 (fun _ : E d => (0 : ℝ)) y = 0 := by rw [iteratedFDeriv_succ_const]; rfl
           change ‖iteratedFDeriv ℝ 2 (fun _ : E d => (0 : ℝ)) y‖ ≤ _
           rw [h0, norm_zero]; positivity⟩
  have hχ_sph : ∀ ζ : Sphere d, ‖U.symm ζ.1 - (e0 d).1‖ ≤ 1 / 10 →
      χ ζ.1 = φ (R • eaChart0Inv d hd (U.symm ζ.1)) := fun ζ hζ => by
    dsimp [χ]; simp only [show ‖U.symm ζ.1 - (e0 d).1‖ < 1 / 4 by linarith, ↓reduceIte]
    have h1 : χ_ext ζ.1 = 1 := by
      change 1 - (fun y => θ ((inner ℝ (y - (e0 d).1) (y - (e0 d).1) - (1 / 10 : ℝ) ^ 2) / (3 * (1 / 10 : ℝ) ^ 2))) (U.symm ζ.1) = 1
      rw [hρ_0 (U.symm ζ.1) hζ, sub_zero]
    have h2 : η_rad ζ.1 = 1 := by
      dsimp [η_rad]; rw [real_inner_self_eq_norm_sq, norm_sphere_val ζ]; norm_num; rw [hθ_0 0 le_rfl]
    rw [h1, h2, one_mul, one_mul]
  have hχ_small : ∀ y : E d, ‖y‖ ≤ 3 / 4 → χ y = 0 := fun y hy => by
    dsimp [χ]; split_ifs with h14
    · exfalso
      have hge : 1 - ‖U.symm y‖ ≤ ‖U.symm y - (e0 d).1‖ := by
        have := norm_sub_norm_le (e0 d).1 (U.symm y)
        rw [norm_sphere_val (e0 d), norm_sub_rev] at this; exact this
      rw [U.symm.norm_map] at hge; linarith
    · rfl
  have hχ_supp : ∀ y : E d, χ y ≠ 0 →
      ‖U.symm y - (e0 d).1‖ < 1 / 5 ∧ |‖y‖ ^ 2 - 1| < r_t ∧ φ (R • eaChart0Inv d hd (U.symm y)) ≠ 0 := fun y hy => by
    by_cases h14 : ‖U.symm y - (e0 d).1‖ < 1 / 4
    · have hval : χ y = χ_ext y * η_rad y * φ (R • g y) := by dsimp [χ]; simp only [h14, ↓reduceIte]
      rw [hval] at hy
      have hne1 : χ_ext y ≠ 0 := fun h0 => hy (by rw [h0, zero_mul, zero_mul])
      have hne2 : η_rad y ≠ 0 := fun h0 => hy (by rw [h0, mul_zero, zero_mul])
      have hne3 : φ (R • g y) ≠ 0 := fun h0 => hy (by rw [h0, mul_zero])
      have hlt15 : ‖U.symm y - (e0 d).1‖ < 1 / 5 := by
        by_contra hge; push Not at hge
        apply hne1
        change 1 - (fun z => θ ((inner ℝ (z - (e0 d).1) (z - (e0 d).1) - (1 / 10 : ℝ) ^ 2) / (3 * (1 / 10 : ℝ) ^ 2))) (U.symm y) = 0
        rw [hρ_1 (U.symm y) (by linarith), sub_self]
      have hlt_rad : |‖y‖ ^ 2 - 1| < r_t := by
        by_contra hge; push Not at hge
        apply hne2; dsimp [η_rad]; rw [real_inner_self_eq_norm_sq]
        have hsq1 : (1 : ℝ) ≤ ((‖y‖ ^ 2 - 1) / r_t) ^ 2 := by
          rw [← sq_abs]
          have h1 : 1 ≤ |(‖y‖ ^ 2 - 1) / r_t| := by rw [abs_div, abs_of_pos hrt_pos, one_le_div hrt_pos]; exact hge
          nlinarith
        rw [hθ_1 _ hsq1, sub_self]
      exact ⟨hlt15, hlt_rad, hne3⟩
    · have hval : χ y = 0 := by dsimp [χ]; simp only [h14, ↓reduceIte]
      exact (hy hval).elim
  exact ⟨hχ_cd, hχ_sph, hχ_small, hχ_supp,
    fun y => (hχ_bd y).1, fun y => (hχ_bd y).2.1, fun y => (hχ_bd y).2.2⟩

/-! ### Section 2: Joint Continuity of Weighted Kernel Derivatives & `y`-Derivative Bounds -/

private lemma fderiv_shift_grad_snd {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {φ : E' → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (R : ℝ) (y z : E') :
    fderiv ℝ (fun w : E' => φ (R • (y - w))) z = (-R) • fderiv ℝ φ (R • (y - z)) := by
  let L : E' →L[ℝ] E' := (-R) • ContinuousLinearMap.id ℝ E'
  have hadd : HasFDerivAt (fun w : E' => w + R • y) (ContinuousLinearMap.id ℝ E') (L z) :=
    (hasFDerivAt_id (L z)).add_const (R • y)
  have hφ_at : HasFDerivAt (fun w : E' => φ (w + R • y)) (fderiv ℝ φ (L z + R • y)) (L z) := by
    have h := (hφ.differentiable (by simp) (L z + R • y)).hasFDerivAt.comp (L z) hadd
    rw [ContinuousLinearMap.comp_id] at h; exact h
  have hfn : (fun w : E' => φ (R • (y - w))) = (fun w => φ (w + R • y)) ∘ L := by
    funext w; change φ (R • (y - w)) = φ ((-R) • w + R • y)
    congr 1; rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
  have harg : L z + R • y = R • (y - z) := by
    change (-R) • z + R • y = _; rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
  rw [hfn, (hφ_at.comp z L.hasFDerivAt).fderiv, harg]
  ext v; change fderiv ℝ φ (R • (y - z)) ((-R) • v) = (-R) * fderiv ℝ φ (R • (y - z)) v
  rw [map_smul, smul_eq_mul]

private lemma iteratedFDeriv_two_shift_grad_snd {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {φ : E' → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (R : ℝ) (y z : E') :
    iteratedFDeriv ℝ 2 (fun w : E' => φ (R • (y - w))) z = (R ^ 2) • iteratedFDeriv ℝ 2 φ (R • (y - z)) := by
  ext mv
  let L : E' →L[ℝ] E' := (-R) • ContinuousLinearMap.id ℝ E'
  have hfn : (fun w : E' => φ (R • (y - w))) = (fun w => φ (w + R • y)) ∘ L := by
    funext w; change φ (R • (y - w)) = φ ((-R) • w + R • y)
    congr 1; rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun w : E' => φ (w + R • y)) :=
    hφ.comp (contDiff_id.add contDiff_const)
  rw [hfn, L.iteratedFDeriv_comp_right hshift z (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_right]
  have harg : L z + R • y = R • (y - z) := by
    change (-R) • z + R • y = _; rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
  rw [harg]
  have hsm : (fun i : Fin 2 => L (mv i)) = fun i : Fin 2 => (-R) • mv i := rfl
  rw [hsm, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [smul_apply, smul_eq_mul]

private lemma weighted_shift_grad_const_mul_d2 {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {g : E' → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (z : E') :
    iteratedFDeriv ℝ 2 (fun w => c * g w) z = c • iteratedFDeriv ℝ 2 g z := by
  change iteratedFDeriv ℝ 2 (c • g) z = c • iteratedFDeriv ℝ 2 g z
  exact iteratedFDeriv_const_smul_apply (f := g) (a := c) (x := z) (i := 2) (hg.contDiffAt.of_le (by simp))

private lemma weighted_shift_grad_contDiff_two_aux {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {φ : E' → ℝ} (hcd_φ : ContDiff ℝ (⊤ : ℕ∞) φ) (R : ℝ) {χ : E' → ℝ} (hχ_cont : Continuous χ) :
    let Km : E' → E' → ℝ := fun z y => χ y * φ (R • (y - z))
    (∀ y : E', ContDiff ℝ 2 (fun z => Km z y)) ∧
    Continuous (Function.uncurry Km) ∧
    Continuous (fun p : E' × E' => fderiv ℝ (fun z => Km z p.2) p.1) ∧
    Continuous (fun p : E' × E' => iteratedFDeriv ℝ 2 (fun z => Km z p.2) p.1) := by
  intro Km
  have hg_cd : ∀ y : E', ContDiff ℝ (⊤ : ℕ∞) (fun z => φ (R • (y - z))) := fun y =>
    hcd_φ.comp ((contDiff_const.sub contDiff_id).const_smul R)
  have hsub_cont : Continuous (fun p : E' × E' => R • (p.2 - p.1)) :=
    (continuous_snd.sub continuous_fst).const_smul R
  refine ⟨fun y => contDiff_const.mul ((hg_cd y).of_le (by simp)),
    (hχ_cont.comp continuous_snd).mul (hcd_φ.continuous.comp hsub_cont), ?_, ?_⟩
  · have heq : (fun p : E' × E' => fderiv ℝ (fun z => Km z p.2) p.1) =
        fun p => χ p.2 • ((-R) • fderiv ℝ φ (R • (p.2 - p.1))) := by
      funext p
      have h1 : fderiv ℝ (fun z => Km z p.2) p.1 = χ p.2 • fderiv ℝ (fun z => φ (R • (p.2 - z))) p.1 :=
        fderiv_const_mul ((hg_cd p.2).differentiable (by simp) p.1) (χ p.2)
      rw [h1, fderiv_shift_grad_snd hcd_φ R p.2 p.1]
    rw [heq]
    have hfd_cont : Continuous (fderiv ℝ φ) := hcd_φ.continuous_fderiv (by simp)
    exact (hχ_cont.comp continuous_snd).smul ((hfd_cont.comp hsub_cont).const_smul (-R))
  · have heq : (fun p : E' × E' => iteratedFDeriv ℝ 2 (fun z => Km z p.2) p.1) =
        fun p => χ p.2 • ((R ^ 2) • iteratedFDeriv ℝ 2 φ (R • (p.2 - p.1))) := by
      funext p
      rw [weighted_shift_grad_const_mul_d2 (hg_cd p.2) (χ p.2) p.1,
        iteratedFDeriv_two_shift_grad_snd hcd_φ R p.2 p.1]
    rw [heq]
    have hd2_cont : Continuous (iteratedFDeriv ℝ 2 φ) :=
      hcd_φ.continuous_iteratedFDeriv (m := 2) (by simp)
    exact (hχ_cont.comp continuous_snd).smul ((hd2_cont.comp hsub_cont).const_smul (R ^ 2))

/-- Joint `C^2` regularity of `Km z y = χ y * fderiv f (R (y - z)) e_a` in `z` with jointly continuous
0th, 1st, 2nd derivatives in `(z, y)`. -/
lemma weighted_shift_grad_contDiff_two {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {R : ℝ} (_hR : 0 < R) (a : Fin (d + 1)) {χ : E d → ℝ} (hχ_cont : Continuous χ) :
    let g_a : E d → E d → ℝ := fun y z => fderiv ℝ f (R • (y - z)) (EuclideanSpace.single a 1)
    let Km : E d → E d → ℝ := fun z y => χ y * g_a y z
    (∀ y : E d, ContDiff ℝ 2 (fun z => Km z y)) ∧
    Continuous (Function.uncurry Km) ∧
    Continuous (fun p : E d × E d => fderiv ℝ (fun z => Km z p.2) p.1) ∧
    Continuous (fun p : E d × E d => iteratedFDeriv ℝ 2 (fun z => Km z p.2) p.1) := by
  have hcd_φ : ContDiff ℝ (⊤ : ℕ∞) (fun u : E d => fderiv ℝ f u (EuclideanSpace.single a (1 : ℝ))) :=
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  exact weighted_shift_grad_contDiff_two_aux hcd_φ R hχ_cont

/-- Derivative bounds in `y` for the 1st and 2nd `z`-derivatives of `g_a y z = fderiv f (R (y - z)) e_a`. -/
lemma shift_grad_z_deriv_in_y_bounds {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {R : ℝ} (hR : 0 < R) (a b c : Fin (d + 1)) (z : E d) :
    let g_a : E d → E d → ℝ := fun y w => fderiv ℝ f (R • (y - w)) (EuclideanSpace.single a 1)
    let q1 : E d → ℝ := fun y => fderiv ℝ (fun w => g_a y w) z (EuclideanSpace.single b 1)
    let q2 : E d → ℝ := fun y => iteratedFDeriv ℝ 2 (fun w => g_a y w) z ![EuclideanSpace.single b 1, EuclideanSpace.single c 1]
    ContDiff ℝ 2 q1 ∧
    (∀ y, |q1 y| ≤ R * ‖iteratedFDeriv ℝ 2 f (R • (y - z))‖) ∧
    (∀ y, ‖fderiv ℝ q1 y‖ ≤ R ^ 2 * ‖iteratedFDeriv ℝ 3 f (R • (y - z))‖) ∧
    (∀ y, ‖iteratedFDeriv ℝ 2 q1 y‖ ≤ R ^ 3 * ‖iteratedFDeriv ℝ 4 f (R • (y - z))‖) ∧
    ContDiff ℝ 2 q2 ∧
    (∀ y, |q2 y| ≤ R ^ 2 * ‖iteratedFDeriv ℝ 3 f (R • (y - z))‖) ∧
    (∀ y, ‖fderiv ℝ q2 y‖ ≤ R ^ 3 * ‖iteratedFDeriv ℝ 4 f (R • (y - z))‖) ∧
    (∀ y, ‖iteratedFDeriv ℝ 2 q2 y‖ ≤ R ^ 4 * ‖iteratedFDeriv ℝ 5 f (R • (y - z))‖) := by
  intro g_a q1 q2
  let φ_a : E d → ℝ := fun u => fderiv ℝ f u (EuclideanSpace.single a 1)
  have hφa_cd : ContDiff ℝ (⊤ : ℕ∞) φ_a := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  let φ_ab : E d → ℝ := fun u => fderiv ℝ φ_a u (EuclideanSpace.single b 1)
  have hφab_cd : ContDiff ℝ (⊤ : ℕ∞) φ_ab := (hφa_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hφa_norm : ∀ (k : ℕ) (u : E d), ‖iteratedFDeriv ℝ k φ_a u‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f u‖ := fun k u => by
    have hL : φ_a = (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))) ∘ fderiv ℝ f := rfl
    rw [hL, ContinuousLinearMap.iteratedFDeriv_comp_left _ ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffAt.of_le (by simp)) le_rfl]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    have hop : ‖ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
        have hn : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
          have h1 : ‖EuclideanSpace.single a (1 : ℝ)‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
          nlinarith [norm_nonneg (EuclideanSpace.single a (1 : ℝ))]
        simpa [hn] using L.le_opNorm (EuclideanSpace.single a (1 : ℝ))
    rw [show ‖iteratedFDeriv ℝ k (fderiv ℝ f) u‖ = ‖iteratedFDeriv ℝ (k + 1) f u‖ by
      rw [iteratedFDeriv_succ_eq_comp_right]; simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]]
    exact mul_le_of_le_one_left (norm_nonneg _) hop
  have hφab_norm : ∀ (k : ℕ) (u : E d), ‖iteratedFDeriv ℝ k φ_ab u‖ ≤ ‖iteratedFDeriv ℝ (k + 2) f u‖ := fun k u => by
    have h1 : ‖iteratedFDeriv ℝ k φ_ab u‖ ≤ ‖iteratedFDeriv ℝ (k + 1) φ_a u‖ := by
      have hL : φ_ab = (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))) ∘ fderiv ℝ φ_a := rfl
      rw [hL, ContinuousLinearMap.iteratedFDeriv_comp_left _ ((hφa_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffAt.of_le (by simp)) le_rfl]
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      have hop : ‖ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
          have hn : ‖EuclideanSpace.single b (1 : ℝ)‖ = 1 := by
            have h1 : ‖EuclideanSpace.single b (1 : ℝ)‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
            nlinarith [norm_nonneg (EuclideanSpace.single b (1 : ℝ))]
          simpa [hn] using L.le_opNorm (EuclideanSpace.single b (1 : ℝ))
      rw [show ‖iteratedFDeriv ℝ k (fderiv ℝ φ_a) u‖ = ‖iteratedFDeriv ℝ (k + 1) φ_a u‖ by
        rw [iteratedFDeriv_succ_eq_comp_right]; simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]]
      exact mul_le_of_le_one_left (norm_nonneg _) hop
    exact h1.trans (hφa_norm (k + 1) u)
  have hq1_eq : q1 = fun y => (-R) * fderiv ℝ φ_a (R • (y - z)) (EuclideanSpace.single b (1 : ℝ)) := by
    funext y; dsimp [q1, g_a]
    change fderiv ℝ (fun w : E d => φ_a (R • (y - w))) z (EuclideanSpace.single b (1 : ℝ)) = _
    rw [fderiv_shift_grad_snd hφa_cd R y z, smul_apply, smul_eq_mul]
  have hq2_eq : q2 = fun y => R ^ 2 * fderiv ℝ φ_ab (R • (y - z)) (EuclideanSpace.single c (1 : ℝ)) := by
    funext y; dsimp [q2, g_a]
    change iteratedFDeriv ℝ 2 (fun w : E d => φ_a (R • (y - w))) z
      ![EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single c (1 : ℝ)] = _
    rw [iteratedFDeriv_two_shift_grad_snd hφa_cd R y z, smul_apply, smul_eq_mul]
    congr 1
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hev : fderiv ℝ φ_ab (R • (y - z)) (EuclideanSpace.single c (1 : ℝ)) =
        fderiv ℝ (fderiv ℝ φ_a) (R • (y - z)) (EuclideanSpace.single c (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ)) := by
      have hL' : φ_ab = (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))) ∘ fderiv ℝ φ_a := rfl
      rw [hL', ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp (R • (y - z))
        ((hφa_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) (R • (y - z))).hasFDerivAt).fderiv]
      rfl
    rw [hev]
    exact (hφa_cd.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt.isSymmSndFDerivAt (by norm_num) _ _
  have hsg_b := shift_grad_deriv_bounds hφa_cd hR b
  have hsg_c := shift_grad_deriv_bounds hφab_cd hR c
  refine ⟨?_, fun y => ?_, fun y => ?_, fun y => ?_, ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · rw [hq1_eq]; exact (contDiff_const.mul (hsg_b.1 z)).of_le (by simp)
  · rw [hq1_eq, abs_mul, abs_neg, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left ((hsg_b.2.2.2.2.2.1 y z).trans (hφa_norm 1 _)) hR.le
  · rw [hq1_eq, fderiv_const_mul ((hsg_b.1 z).differentiable (by simp) y), norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hR]
    have hop : ‖fderiv ℝ (fun y => fderiv ℝ φ_a (R • (y - z)) (EuclideanSpace.single b 1)) y‖ ≤
        R * ‖iteratedFDeriv ℝ 3 f (R • (y - z))‖ :=
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        rw [Real.norm_eq_abs]; exact hsg_b.2.2.2.2.2.2.1 y z v).trans
        (mul_le_mul_of_nonneg_left (hφa_norm 2 _) hR.le)
    exact (mul_le_mul_of_nonneg_left hop hR.le).trans_eq (by ring)
  · rw [hq1_eq, weighted_shift_grad_const_mul_d2 (hsg_b.1 z) (-R) y,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hR]
    have hop : ‖iteratedFDeriv ℝ 2 (fun y => fderiv ℝ φ_a (R • (y - z)) (EuclideanSpace.single b 1)) y‖ ≤
        R ^ 2 * ‖iteratedFDeriv ℝ 4 f (R • (y - z))‖ :=
      (ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun mv => by
        have h2 := hsg_b.2.2.2.2.2.2.2.1 y z (mv 0) (mv 1)
        have heq : mv = ![mv 0, mv 1] := by ext i; fin_cases i <;> rfl
        rw [heq, Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact h2.trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (hφa_norm 3 _) (sq_nonneg R))
    exact (mul_le_mul_of_nonneg_left hop hR.le).trans_eq (by ring)
  · rw [hq2_eq]; exact (contDiff_const.mul (hsg_c.1 z)).of_le (by simp)
  · rw [hq2_eq, abs_mul, abs_of_pos (sq_pos_of_pos hR)]
    exact mul_le_mul_of_nonneg_left ((hsg_c.2.2.2.2.2.1 y z).trans (hφab_norm 1 _)) (sq_nonneg R)
  · rw [hq2_eq, fderiv_const_mul ((hsg_c.1 z).differentiable (by simp) y), norm_smul, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hR)]
    have hop : ‖fderiv ℝ (fun y => fderiv ℝ φ_ab (R • (y - z)) (EuclideanSpace.single c 1)) y‖ ≤
        R * ‖iteratedFDeriv ℝ 4 f (R • (y - z))‖ :=
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        rw [Real.norm_eq_abs]; exact hsg_c.2.2.2.2.2.2.1 y z v).trans
        (mul_le_mul_of_nonneg_left (hφab_norm 2 _) hR.le)
    exact (mul_le_mul_of_nonneg_left hop (sq_nonneg R)).trans_eq (by ring)
  · rw [hq2_eq, weighted_shift_grad_const_mul_d2 (hsg_c.1 z) (R ^ 2) y,
      norm_smul, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hR)]
    have hop : ‖iteratedFDeriv ℝ 2 (fun y => fderiv ℝ φ_ab (R • (y - z)) (EuclideanSpace.single c 1)) y‖ ≤
        R ^ 2 * ‖iteratedFDeriv ℝ 5 f (R • (y - z))‖ :=
      (ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun mv => by
        have h2 := hsg_c.2.2.2.2.2.2.2.1 y z (mv 0) (mv 1)
        have heq : mv = ![mv 0, mv 1] := by ext i; fin_cases i <;> rfl
        rw [heq, Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact h2.trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (hφab_norm 3 _) (sq_nonneg R))
    exact (mul_le_mul_of_nonneg_left hop (sq_nonneg R)).trans_eq (by ring)

/-- Tight cap support for `eaMicroPush`: if `w` vanishes for `‖u‖ ≥ T`, then `eaMicroPush` vanishes
for `‖ζ - U e0‖ > (3 / 2) * T / R`. -/
lemma eaMicroPush_zero_of_dist_gt_three_halves {d : ℕ} (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (hTR : T ≤ R / 16)
    {w : Ed d → Ed d} (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    {ζ : Sphere d} (hζ : (3 / 2 : ℝ) * T / R < ‖ζ.1 - (restrictSphere U (e0 d)).1‖) :
    eaMicroPush d hd U R w ζ = 0 := by
  refine eaMicroPush_eq_zero_of_not_mem d hd U hR hT hTR hw_supp ?_
  rintro ⟨u, hu, rfl⟩
  have hu_lt : ‖u‖ < T := by simpa [Metric.mem_ball, dist_zero_right] using hu
  let v0 : Ed d := R⁻¹ • u
  have hv0_lt : ‖v0‖ < T / R := by
    dsimp [v0]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left hu_lt (inv_pos.mpr hR)
  have hv0_le : ‖v0‖ ≤ 1 / 2 := by
    have : T / R ≤ 1 / 16 := (div_le_iff₀ hR).mpr (by linarith)
    linarith
  have hval : (eaUnitSphere d hd U v0).1 = U (eaChart0 d hd v0) := eaUnitSphere_val_of_le d hd U hv0_le
  have hdist : ‖(eaUnitSphere d hd U v0).1 - (restrictSphere U (e0 d)).1‖ = ‖eaChart0 d hd v0 - (e0 d).1‖ := by
    rw [hval]; change ‖U (eaChart0 d hd v0) - U (e0 d).1‖ = _; rw [← map_sub, U.norm_map]
  have hsq : ‖eaChart0 d hd v0 - (e0 d).1‖ ^ 2 ≤ 2 * ‖v0‖ ^ 2 := by
    have hn1 : ‖eaChart0 d hd v0‖ = 1 := eaChart0_norm d hd hv0_le
    have he1 : ‖(e0 d).1‖ = 1 := norm_sphere_val (e0 d)
    have hsub := norm_sub_sq_real (eaChart0 d hd v0) (e0 d).1
    have hin : inner ℝ (eaChart0 d hd v0) (e0 d).1 = (eaChart0 d hd v0).ofLp 0 := by
      rw [e0, EuclideanSpace.inner_single_right]; simp
    rw [hn1, he1, hin, eaChart0_coord_zero d hd v0] at hsub
    have hsum : rSq d hd v0 + (v0.ofLp ⟨d - 1, by omega⟩) ^ 2 = ‖v0‖ ^ 2 := (norm_sq_ed_eq_rSq_add_sq d hd v0).symm
    have hrSq_le : rSq d hd v0 ≤ 1 / 4 := by have := rSq_le_norm_sq d hd v0; nlinarith [norm_nonneg v0]
    have hsqrt : 1 - rSq d hd v0 ≤ Real.sqrt (1 - rSq d hd v0) := by
      have h1 : 0 ≤ 1 - rSq d hd v0 := by linarith
      have h2 : (1 - rSq d hd v0) ^ 2 ≤ 1 - rSq d hd v0 := by nlinarith [rSq_nonneg d hd v0]
      calc 1 - rSq d hd v0 = Real.sqrt ((1 - rSq d hd v0) ^ 2) := (Real.sqrt_sq h1).symm
        _ ≤ Real.sqrt (1 - rSq d hd v0) := Real.sqrt_le_sqrt h2
    have hcos : 1 - (v0.ofLp ⟨d - 1, by omega⟩) ^ 2 / 2 ≤ Real.cos (v0.ofLp ⟨d - 1, by omega⟩) := by
      let φ := v0.ofLp ⟨d - 1, by omega⟩
      have h2 : Real.cos φ = 1 - 2 * (Real.sin (φ / 2)) ^ 2 := by
        have := Real.cos_two_mul' (φ / 2); have h1 := Real.sin_sq_add_cos_sq (φ / 2)
        rw [show 2 * (φ / 2) = φ by ring] at this; linarith
      have hsin : (Real.sin (φ / 2)) ^ 2 ≤ (φ / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (φ / 2)), ← sq_abs (φ / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) (@Real.abs_sin_le_abs (φ / 2)) 2
      rw [h2]; linarith
    have hprod : 1 - ‖v0‖ ^ 2 ≤ Real.sqrt (1 - rSq d hd v0) * Real.cos (v0.ofLp ⟨d - 1, by omega⟩) := by
      have h2 : 0 ≤ 1 - (v0.ofLp ⟨d - 1, by omega⟩) ^ 2 / 2 := by
        have := abs_last_le_norm d hd v0; rw [abs_le] at this; nlinarith
      calc 1 - ‖v0‖ ^ 2 = 1 - (rSq d hd v0 + (v0.ofLp ⟨d - 1, by omega⟩) ^ 2) := by rw [hsum]
        _ ≤ (1 - rSq d hd v0) * (1 - (v0.ofLp ⟨d - 1, by omega⟩) ^ 2 / 2) := by
            nlinarith [rSq_nonneg d hd v0, sq_nonneg (v0.ofLp ⟨d - 1, by omega⟩)]
        _ ≤ Real.sqrt (1 - rSq d hd v0) * Real.cos (v0.ofLp ⟨d - 1, by omega⟩) :=
            mul_le_mul hsqrt hcos h2 (Real.sqrt_nonneg _)
    linarith
  have hlt_sq : ‖eaChart0 d hd v0 - (e0 d).1‖ ^ 2 < ((3 / 2 : ℝ) * T / R) ^ 2 := by
    have h1 : ‖v0‖ ^ 2 < (T / R) ^ 2 := pow_lt_pow_left₀ hv0_lt (norm_nonneg v0) (by norm_num)
    have h2 : ((3 / 2 : ℝ) * T / R) ^ 2 = (9 / 4 : ℝ) * (T / R) ^ 2 := by ring
    nlinarith
  rw [hdist] at hζ
  have hge_sq : ((3 / 2 : ℝ) * T / R) ^ 2 < ‖eaChart0 d hd v0 - (e0 d).1‖ ^ 2 :=
    pow_lt_pow_left₀ hζ (by positivity) (by norm_num)
  linarith

/-- Radial defect between an ambient point `xU` close to `e0` (`|‖xU‖^2 - 1| < r_t`) and `eaChart0 (eaChart0Inv xU)`. -/
lemma norm_sub_eaChart0_eaChart0Inv_lt {d : ℕ} (hd : 2 ≤ d) {xU : E d} {r_t : ℝ} (hrt : 0 < r_t)
    (hxU0 : 4 / 5 < xU.ofLp 0) (hgy_le : ‖eaChart0Inv d hd xU‖ ≤ 1 / 2) (hrad_lt : |‖xU‖ ^ 2 - 1| < r_t) :
    ‖xU - eaChart0 d hd (eaChart0Inv d hd xU)‖ < 2 * r_t := by
  let u := eaChart0Inv d hd xU
  have hrSq_u : rSq d hd u = ∑ i : Fin (d - 1), (xU.ofLp ⟨i.1 + 1, by omega⟩) ^ 2 := by
    unfold rSq; exact Finset.sum_congr rfl fun i _ => by rw [eaChart0Inv_coord_mid d hd xU i]
  have hmid_zero : ∀ i : Fin (d - 1), (xU - eaChart0 d hd u).ofLp ⟨i.1 + 1, by omega⟩ = 0 := fun i => by
    rw [PiLp.sub_apply, eaChart0_coord_mid d hd u i, eaChart0Inv_coord_mid d hd xU i, sub_self]
  let s1 : ℝ := Real.sqrt (1 - rSq d hd u)
  let s2 : ℝ := Real.sqrt ((xU.ofLp 0) ^ 2 + (xU.ofLp ⟨d, by omega⟩) ^ 2)
  have hrSq_le : rSq d hd u ≤ 1 / 4 := by have := rSq_le_norm_sq d hd u; nlinarith [norm_nonneg u]
  have hs1_ge : 1 / 2 ≤ s1 := by
    dsimp [s1]; rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs2_ge : 1 / 2 ≤ s2 := by
    dsimp [s2]; rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (xU.ofLp ⟨d, by omega⟩)])
  have hs2_sq : s2 ^ 2 = ‖xU‖ ^ 2 - rSq d hd u := by
    dsimp [s2]; rw [Real.sq_sqrt (by positivity), norm_sq_amb_eq d hd xU, hrSq_u]; ring
  have hs1_sq : s1 ^ 2 = 1 - rSq d hd u := Real.sq_sqrt (by linarith)
  have hcos_eq : Real.cos (u.ofLp ⟨d - 1, by omega⟩) = xU.ofLp 0 / s2 := by
    rw [eaChart0Inv_coord_last d hd xU, Real.cos_arctan]
    have h1 : Real.sqrt (1 + (xU.ofLp ⟨d, by omega⟩ / xU.ofLp 0) ^ 2) = s2 / xU.ofLp 0 := by
      rw [div_pow, one_add_div (sq_pos_of_pos (by linarith : 0 < xU.ofLp 0)).ne',
        Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]
    rw [h1, one_div_div]
  have hsin_eq : Real.sin (u.ofLp ⟨d - 1, by omega⟩) = xU.ofLp ⟨d, by omega⟩ / s2 := by
    rw [eaChart0Inv_coord_last d hd xU, Real.sin_arctan]
    have h1 : Real.sqrt (1 + (xU.ofLp ⟨d, by omega⟩ / xU.ofLp 0) ^ 2) = s2 / xU.ofLp 0 := by
      rw [div_pow, one_add_div (sq_pos_of_pos (by linarith : 0 < xU.ofLp 0)).ne',
        Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]
    rw [h1, div_div_div_cancel_right₀ (by linarith : xU.ofLp 0 ≠ 0)]
  have h0_diff : (xU - eaChart0 d hd u).ofLp 0 = (s2 - s1) * (xU.ofLp 0 / s2) := by
    rw [PiLp.sub_apply, eaChart0_coord_zero d hd u, hcos_eq]; dsimp [s1]; field_simp [(by linarith : s2 ≠ 0)]
  have hd_diff : (xU - eaChart0 d hd u).ofLp ⟨d, by omega⟩ = (s2 - s1) * (xU.ofLp ⟨d, by omega⟩ / s2) := by
    rw [PiLp.sub_apply, eaChart0_coord_last d hd u, hsin_eq]; dsimp [s1]; field_simp [(by linarith : s2 ≠ 0)]
  have hnorm_sq_eq : ‖xU - eaChart0 d hd u‖ ^ 2 = (s2 - s1) ^ 2 := by
    rw [norm_sq_amb_eq d hd (xU - eaChart0 d hd u), h0_diff, hd_diff]
    have hmid0 : ∑ i : Fin (d - 1), ((xU - eaChart0 d hd u).ofLp ⟨i.1 + 1, by omega⟩) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hmid_zero i, zero_pow two_ne_zero]
    rw [hmid0, add_zero]
    have hcs : (xU.ofLp 0 / s2) ^ 2 + (xU.ofLp ⟨d, by omega⟩ / s2) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, show (xU.ofLp 0) ^ 2 + (xU.ofLp ⟨d, by omega⟩) ^ 2 = s2 ^ 2 by
        dsimp [s2]; rw [Real.sq_sqrt (by positivity)]]
      exact div_self (sq_pos_of_pos (by linarith)).ne'
    calc ((s2 - s1) * (xU.ofLp 0 / s2)) ^ 2 + ((s2 - s1) * (xU.ofLp ⟨d, by omega⟩ / s2)) ^ 2
        = (s2 - s1) ^ 2 * ((xU.ofLp 0 / s2) ^ 2 + (xU.ofLp ⟨d, by omega⟩ / s2) ^ 2) := by ring
      _ = (s2 - s1) ^ 2 := by rw [hcs, mul_one]
  have hs_diff : |s2 - s1| < r_t := by
    have hfac : |s2 - s1| * (s2 + s1) = |‖xU‖ ^ 2 - 1| := by
      rw [← abs_of_pos (by linarith : 0 < s2 + s1), ← abs_mul,
        show (s2 - s1) * (s2 + s1) = s2 ^ 2 - s1 ^ 2 by ring, hs2_sq, hs1_sq]; ring_nf
    have hge1 : 1 ≤ s2 + s1 := by linarith
    nlinarith [abs_nonneg (s2 - s1)]
  have hnorm_eq : ‖xU - eaChart0 d hd u‖ = |s2 - s1| := by
    rw [← sq_abs (s2 - s1)] at hnorm_sq_eq
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hnorm_sq_eq
  dsimp only [u] at hnorm_eq; linarith

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailPart
