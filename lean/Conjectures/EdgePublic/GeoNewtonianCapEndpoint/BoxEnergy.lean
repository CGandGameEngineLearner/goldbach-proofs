import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs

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

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy

/-! ### Section 1: Box Energy Definitions and Dyadic Kernel Decompositions -/

/-- Exact microscopic chord-distance Newtonian box energy `E_D(k)`. -/
def E_box_chord (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R : ℝ)
    (M : ℕ) (pts : Fin M → Ed d) (ρ : ℝ) (S : Set (Ed d)) : ℝ :=
  bivSignedOffDiag d M pts ρ S
    (fun x y => ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ (-((d : ℝ) - 1)))

/-- Short-kernel chord-distance box energy `E_D(h_L)`. -/
def E_box_short_chord (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R L : ℝ)
    (M : ℕ) (pts : Fin M → Ed d) (ρ : ℝ) (S : Set (Ed d)) : ℝ :=
  bivSignedOffDiag d M pts ρ S
    (fun x y => shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖)

/-- Flat-coordinate short-kernel box energy `H_D(A)`. -/
def H_box (d : ℕ) (L : ℝ) (A : Ed d →L[ℝ] Ed d)
    (M : ℕ) (pts : Fin M → Ed d) (ρ : ℝ) (S : Set (Ed d)) : ℝ :=
  bivSignedOffDiag d M pts ρ S
    (fun x y => shortK ((d : ℝ) - 1) L ‖A (x - y)‖)

/-- First variation `H_D'(A)[B]` of `H_box` in matrix direction `B`. -/
def H_box_deriv (d : ℕ) (L : ℝ) (A B : Ed d →L[ℝ] Ed d)
    (M : ℕ) (pts : Fin M → Ed d) (ρ : ℝ) (S : Set (Ed d)) : ℝ :=
  bivSignedOffDiag d M pts ρ S
    (fun x y => if x = y then 0 else
      (shortKDeriv ((d : ℝ) - 1) L ‖A (x - y)‖ / ‖A (x - y)‖) * inner ℝ (A (x - y)) (B (x - y)))

/-- Helper: `tailK s L r - tailK s (2 * L) r = shellK s ((2 * L)^(-2)) (L^(-2)) r`. -/
lemma tailK_sub_tailK_two {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (r : ℝ) :
    tailK s L r = ShortKernel.shellK s ((2 * L) ^ (-2 : ℝ)) (L ^ (-2 : ℝ)) r + tailK s (2 * L) r := by
  unfold tailK ShortKernel.shellK
  rw [← mul_add]; congr 1
  set a := (2 * L) ^ (-2 : ℝ)
  set b := L ^ (-2 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hb : 0 < b := Real.rpow_pos_of_pos hL _
  have hab : a < b := by
    dsimp [a, b]
    rw [rpow_neg_two_eq_inv_sq (by positivity), rpow_neg_two_eq_inv_sq hL]
    exact inv_strictAnti₀ (by positivity) (by nlinarith)
  have hdisj : Disjoint (Ioo (0 : ℝ) a) (Ioo a b) :=
    disjoint_left.mpr fun _ h1 h2 => not_lt_of_gt h1.2 h2.1
  have hint_b : IntegrableOn (fun t : ℝ => Real.exp (-t * r ^ 2) * t ^ (s / 2 - 1)) (Ioo (0 : ℝ) b) volume := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp b * (Real.exp (-t) * t ^ (s / 2 - 1))) (Ioo (0 : ℝ) b) volume :=
      (show IntegrableOn (fun t : ℝ => Real.exp b * (Real.exp (-t) * t ^ (s / 2 - 1))) (Ioi (0 : ℝ)) volume from
        (Real.GammaIntegral_convergent (half_pos hs)).const_mul (Real.exp b)).mono_set Ioo_subset_Ioi_self
    refine hdom.mono' ?_ ?_
    · exact (((continuous_exp.comp ((continuous_id.neg).mul continuous_const)).continuousOn.mul
        ((continuousOn_id (s := Ioo (0 : ℝ) b)).rpow_const fun t ht => Or.inl (ne_of_gt ht.1))).aestronglyMeasurable
        measurableSet_Ioo)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.1.le _))]
      have hexp1 : Real.exp (-t * r ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1, sq_nonneg r])
      have hexp2 : 1 ≤ Real.exp b * Real.exp (-t) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [ht.2])
      calc Real.exp (-t * r ^ 2) * t ^ (s / 2 - 1)
          ≤ 1 * t ^ (s / 2 - 1) := mul_le_mul_of_nonneg_right hexp1 (Real.rpow_nonneg ht.1.le _)
        _ ≤ (Real.exp b * Real.exp (-t)) * t ^ (s / 2 - 1) :=
            mul_le_mul_of_nonneg_right hexp2 (Real.rpow_nonneg ht.1.le _)
        _ = Real.exp b * (Real.exp (-t) * t ^ (s / 2 - 1)) := by ring
  rw [add_comm, ← setIntegral_union hdisj measurableSet_Ioo
    (hint_b.mono_set (Ioo_subset_Ioo_right hab.le)) (hint_b.mono_set (Ioo_subset_Ioo_left ha.le))]
  refine setIntegral_congr_set ?_
  have hdiff : (Ioo (0 : ℝ) a ∪ Ioo a b : Set ℝ) = Ioo 0 b \ {a} := by
    ext t; simp only [mem_union, mem_Ioo, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, lt_trans h2 hab⟩, ne_of_lt h2⟩
      · exact ⟨⟨lt_trans ha h1, h2⟩, ne_of_gt h1⟩
    · rintro ⟨⟨h1, h2⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨hgt, h2⟩
  rw [hdiff]
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · have hsub : Ioo (0 : ℝ) b \ (Ioo 0 b \ {a}) ⊆ {a} := fun t ht => by
      by_contra hne; exact ht.2 ⟨ht.1, hne⟩
    exact measure_mono_null hsub (measure_singleton a)
  · have hsub : (Ioo (0 : ℝ) b \ {a}) \ Ioo 0 b = ∅ := Set.sdiff_eq_empty.mpr Set.sdiff_subset
    rw [hsub, measure_empty]

/-- Exact finite dyadic decomposition of `tailK s L r`. -/
lemma tailK_dyadic_decomp {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (J : ℕ) (r : ℝ) :
    tailK s L r =
      (∑ j ∈ Finset.range J, ShortKernel.shellK s ((2 * ((2 : ℝ) ^ j * L)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j * L) ^ (-2 : ℝ)) r) +
        tailK s ((2 : ℝ) ^ J * L) r := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    have hstep := tailK_sub_tailK_two hs (by positivity : 0 < (2 : ℝ) ^ k * L) r
    have h2eq : 2 * ((2 : ℝ) ^ k * L) = (2 : ℝ) ^ (k + 1) * L := by rw [pow_succ]; ring
    rw [h2eq] at hstep ⊢
    exact hstep

/-- Exact finite dyadic decomposition of `shortK s (2 ^ k_L) r` for `r > 0`. -/
lemma shortK_dyadic_decomp {s : ℝ} (hs : 0 < s) (k_L : ℕ) {r : ℝ} (hr : 0 < r) :
    shortK s ((2 : ℝ) ^ k_L) r =
      shortK s 1 r +
        ∑ j ∈ Finset.range k_L, ShortKernel.shellK s ((2 * (2 : ℝ) ^ j) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)) r := by
  have h1 := shortK_add_tailK hs zero_lt_one hr
  have h2 := shortK_add_tailK hs (by positivity : 0 < (2 : ℝ) ^ k_L) hr
  have h3 := tailK_dyadic_decomp hs zero_lt_one k_L r
  simp only [mul_one] at h3
  linarith

/-- Measurability of `shortK s L` on `ℝ` via continuity on `{0}ᶜ`. -/
lemma measurable_shortK {s L : ℝ} (hs : 0 < s) (hL : 0 < L) : Measurable (shortK s L) := by
  have hcont : ContinuousOn (shortK s L) ({0}ᶜ) := by
    intro r hr
    have habs_pos : 0 < |r| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp hr)
    have hc1 : ContinuousAt (shortK s L) |r| :=
      (shortK_contDiffOn_two hs hL).continuousOn.continuousAt (Ioi_mem_nhds habs_pos)
    have hc2 : ContinuousAt (fun x : ℝ => shortK s L |x|) r := hc1.comp continuous_abs.continuousAt
    have heq : shortK s L = fun x : ℝ => shortK s L |x| := by funext x; unfold shortK; simp [sq_abs]
    rw [heq]; exact hc2.continuousWithinAt
  exact hcont.measurable_of_countable_compl (by simp)

/-- Elementary convergent dyadic series `∑_{j < n} 2^(-j) * (log(2 * 2^j))^2 ≤ 20`. -/
lemma sum_dyadic_log_sq_le (n : ℕ) :
    ∑ j ∈ Finset.range n, ((2 : ℝ) ^ j)⁻¹ * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 ≤ 20 := by
  have hterm : ∀ j : ℕ, ((2 : ℝ) ^ j)⁻¹ * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 ≤
      5 * ((3 / 4 : ℝ) ^ j) := fun j => by
    have hlog : Real.log (2 * (2 : ℝ) ^ j) ≤ (j : ℝ) + 1 := by
      rw [← pow_succ', Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        simpa using Real.log_le_log (by norm_num) h1
      have : ((j + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((j + 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      push_cast at this ⊢; linarith
    have hsq : (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 :=
      sq_le_sq' (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (2 : ℝ) ^ j by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); linarith)]) hlog
    have hpoly : ((j : ℝ) + 1) ^ 2 ≤ 5 * ((3 / 2 : ℝ) ^ j) := by
      clear hlog hsq
      induction j with
      | zero => norm_num
      | succ k ih =>
        push_cast
        rcases le_or_gt k 4 with hk4 | hk4
        · interval_cases k <;> norm_num
        · have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk4
          have hstep : ((k : ℝ) + 1 + 1) ^ 2 ≤ (3 / 2 : ℝ) * ((k : ℝ) + 1) ^ 2 := by nlinarith
          have hpow : (5 : ℝ) * (3 / 2 : ℝ) ^ (k + 1) = (3 / 2 : ℝ) * (5 * (3 / 2 : ℝ) ^ k) := by rw [pow_succ]; ring
          linarith
    calc ((2 : ℝ) ^ j)⁻¹ * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2
        ≤ ((2 : ℝ) ^ j)⁻¹ * ((j : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ ((2 : ℝ) ^ j)⁻¹ * (5 * ((3 / 2 : ℝ) ^ j)) := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = 5 * ((3 / 4 : ℝ) ^ j) := by
          rw [show (3 / 4 : ℝ) = (2 : ℝ)⁻¹ * (3 / 2 : ℝ) by ring, mul_pow, inv_pow]; ring
  calc ∑ j ∈ Finset.range n, ((2 : ℝ) ^ j)⁻¹ * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2
      ≤ ∑ j ∈ Finset.range n, 5 * ((3 / 4 : ℝ) ^ j) := Finset.sum_le_sum fun j _ => hterm j
    _ = 5 * ∑ j ∈ Finset.range n, (3 / 4 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ 5 * 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
        have hdiv : ((3 / 4 : ℝ) ^ n - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ n) := by ring
        rw [hdiv]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) n]
    _ = 20 := by norm_num

/-! ### Section 2: Global Smooth Extension of `eaMicro` and Eq. (15) Short-Kernel Truncation -/

/-- Globally smooth extension of `eaMicro d hd U R` agreeing with `eaMicro` on `closedBall 0 (R / 4)`. -/
def eaMicroSmooth (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R : ℝ) (u : Ed d) : E d :=
  if ‖u‖ < (5 / 8) * R then radCutEd (R / 4) u • eaMicro d hd U R u else 0

lemma eaMicroSmooth_eq_eaMicro (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ} (hR : 0 < R)
    {u : Ed d} (hu : ‖u‖ ≤ R / 4) :
    eaMicroSmooth d hd U R u = eaMicro d hd U R u := by
  unfold eaMicroSmooth
  have hlt : ‖u‖ < (5 / 8) * R := by linarith
  simp only [hlt, ↓reduceIte, radCutEd_eq_one (by linarith) hu, one_smul]

lemma eaMicroSmooth_eq_zero (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ} (hR : 0 < R)
    {u : Ed d} (hu : R / 2 ≤ ‖u‖) :
    eaMicroSmooth d hd U R u = 0 := by
  unfold eaMicroSmooth
  by_cases hlt : ‖u‖ < (5 / 8) * R
  · simp only [hlt, ↓reduceIte, radCutEd_eq_zero (r := R / 4) (v := u) (by linarith) (by linarith), zero_smul]
  · simp only [hlt, ↓reduceIte]

lemma eaMicroSmooth_contDiff (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (eaMicroSmooth d hd U R) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_or_ge ‖u‖ ((9 / 16) * R) with hlt | hge
  · have hopen : IsOpen {z : Ed d | ‖z‖ < (5 / 8) * R} := isOpen_lt continuous_norm continuous_const
    have hmem : u ∈ {z : Ed d | ‖z‖ < (5 / 8) * R} := by show ‖u‖ < (5 / 8) * R; linarith
    have hev : eaMicroSmooth d hd U R =ᶠ[𝓝 u] fun z => radCutEd (R / 4) z • eaMicro d hd U R z := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      have hz' : ‖z‖ < (5 / 8) * R := hz
      simp only [eaMicroSmooth, hz', ↓reduceIte]
    have hball : u ∈ Metric.ball (0 : Ed d) (3 / 4 * R) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    exact ((radCutEd_contDiff (R / 4)).contDiffAt.smul
      ((eaMicro_contDiffOn d hd U hR).contDiffAt (Metric.isOpen_ball.mem_nhds hball))).congr_of_eventuallyEq hev
  · have hopen : IsOpen {z : Ed d | R / 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hmem : u ∈ {z : Ed d | R / 2 < ‖z‖} := by show R / 2 < ‖u‖; linarith
    have hev : eaMicroSmooth d hd U R =ᶠ[𝓝 u] fun _ => (0 : E d) := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      exact eaMicroSmooth_eq_zero d hd U hR (by linarith [show R / 2 < ‖z‖ from hz])
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Scaled `C^4` composition bound on `f (eaMicroSmooth x - eaMicroSmooth y)` inside `ball 0 (R / 4)`. -/
lemma norm_iteratedFDeriv_eaMicro_diff_comp (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_comp > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R T : ℝ}, 1 ≤ R → 1 ≤ T → T ≤ R →
      ∀ {f : E d → ℝ}, ContDiff ℝ 4 f →
      ∀ {A_f : ℝ}, 0 ≤ A_f →
      ∀ {x y : Ed d}, ‖x‖ < R / 4 → ‖y‖ < R / 4 →
      (∀ i ≤ 4, ‖iteratedFDeriv ℝ i f (eaMicro d hd U R x - eaMicro d hd U R y)‖ ≤ A_f * T ^ (-(i : ℤ))) →
      ∀ k ≤ 4,
        ‖iteratedFDeriv ℝ k (Function.uncurry fun x' y' : Ed d =>
          f (eaMicroSmooth d hd U R x' - eaMicroSmooth d hd U R y')) (x, y)‖ ≤
          C_comp * A_f * T ^ (-(k : ℤ)) := by
  obtain ⟨C1, hC1_pos, hC1⟩ := eaMicro_iteratedFDeriv_bound d hd 1
  obtain ⟨C2, hC2_pos, hC2⟩ := eaMicro_iteratedFDeriv_bound d hd 2
  obtain ⟨C3, hC3_pos, hC3⟩ := eaMicro_iteratedFDeriv_bound d hd 3
  obtain ⟨C4, hC4_pos, hC4⟩ := eaMicro_iteratedFDeriv_bound d hd 4
  let D0 : ℝ := max 1 (2 * max C1 (max C2 (max C3 C4)))
  have hD0_ge1 : 1 ≤ D0 := le_max_left _ _
  refine ⟨24 * D0 ^ 4, by positivity, fun U {R T} hR1 hT1 hTR {f} hf_cd {A_f} hAf {x y} hx hy hf_bd k hk => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hT_pos : 0 < T := by linarith
  let Φ : Ed d × Ed d → E d := fun p => eaMicroSmooth d hd U R p.1 - eaMicroSmooth d hd U R p.2
  have hΦ_cd : ContDiff ℝ 4 Φ :=
    (((eaMicroSmooth_contDiff d hd U hR_pos).of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
      contDiff_fst).sub
    (((eaMicroSmooth_contDiff d hd U hR_pos).of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
      contDiff_snd)
  -- Scaling trick: `f ∘ Φ = (fun w => f (T • w)) ∘ (fun p => T⁻¹ • Φ p)`!
  let fT : E d → ℝ := fun w => f (T • w)
  let ΦT : Ed d × Ed d → E d := fun p => T⁻¹ • Φ p
  have hfT_cd : ContDiff ℝ 4 fT := hf_cd.comp ((T • ContinuousLinearMap.id ℝ (E d)).contDiff)
  have hΦT_cd : ContDiff ℝ 4 ΦT := ((T⁻¹ • ContinuousLinearMap.id ℝ (E d)).contDiff).comp hΦ_cd
  have hcomp_eq : (Function.uncurry fun x' y' : Ed d =>
      f (eaMicroSmooth d hd U R x' - eaMicroSmooth d hd U R y')) = fT ∘ ΦT := by
    funext ⟨x', y'⟩; dsimp [fT, ΦT, Φ]; rw [smul_inv_smul₀ hT_pos.ne']
  rw [hcomp_eq]
  have hΦxy : Φ (x, y) = eaMicro d hd U R x - eaMicro d hd U R y := by
    dsimp [Φ]
    rw [eaMicroSmooth_eq_eaMicro d hd U hR_pos hx.le, eaMicroSmooth_eq_eaMicro d hd U hR_pos hy.le]
  have hfT_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i fT (ΦT (x, y))‖ ≤ A_f := fun i hi => by
    have hT_clm : fT = f ∘ (T • ContinuousLinearMap.id ℝ (E d)) := rfl
    rw [hT_clm, (T • ContinuousLinearMap.id ℝ (E d)).iteratedFDeriv_comp_right hf_cd (ΦT (x, y))
      (by change ((i : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast (by omega : i ≤ 4))]
    have h1 := (iteratedFDeriv ℝ i f ((T • ContinuousLinearMap.id ℝ (E d)) (ΦT (x, y)))).norm_compContinuousLinearMap_le
      (fun _ => T • ContinuousLinearMap.id ℝ (E d))
    have hval : (T • ContinuousLinearMap.id ℝ (E d)) (ΦT (x, y)) = eaMicro d hd U R x - eaMicro d hd U R y := by
      dsimp [ΦT]; rw [smul_apply, ContinuousLinearMap.id_apply, smul_inv_smul₀ hT_pos.ne', hΦxy]
    rw [hval] at h1
    have hT_norm : ‖T • ContinuousLinearMap.id ℝ (E d)‖ ≤ T := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT_pos]
      have hid : ‖ContinuousLinearMap.id ℝ (E d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      nlinarith
    have hprod : ∏ _a : Fin i, ‖T • ContinuousLinearMap.id ℝ (E d)‖ ≤ T ^ i := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hT_norm i
    have hfi := hf_bd i (by omega)
    have hval_eq : (T • ContinuousLinearMap.id ℝ (E d)) (ΦT (x, y)) = eaMicro d hd U R x - eaMicro d hd U R y := by
      simp only [ΦT, Φ, smul_apply, ContinuousLinearMap.id_apply, smul_inv_smul₀ hT_pos.ne',
        eaMicroSmooth_eq_eaMicro d hd U hR_pos hx.le, eaMicroSmooth_eq_eaMicro d hd U hR_pos hy.le]
    rw [hval_eq]
    calc ‖(iteratedFDeriv ℝ i f (eaMicro d hd U R x - eaMicro d hd U R y)).compContinuousLinearMap _‖
        ≤ ‖iteratedFDeriv ℝ i f (eaMicro d hd U R x - eaMicro d hd U R y)‖ * T ^ i :=
          h1.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
      _ ≤ (A_f * T ^ (-(i : ℤ))) * T ^ i := mul_le_mul_of_nonneg_right hfi (by positivity)
      _ = A_f := by rw [zpow_neg, zpow_natCast]; field_simp [(pow_pos hT_pos i).ne']
  have hΦ_deriv : ∀ i, 1 ≤ i → i ≤ 4 → ‖iteratedFDeriv ℝ i Φ (x, y)‖ ≤ D0 * R ^ (1 - (i : ℤ)) := fun i hi1 hi4 => by
    have hbd_ea : ∀ u : Ed d, ‖u‖ < R / 4 → ‖iteratedFDeriv ℝ i (eaMicroSmooth d hd U R) u‖ ≤
        (D0 / 2) * R ^ (1 - (i : ℤ)) := fun u hu => by
      have hev : eaMicroSmooth d hd U R =ᶠ[𝓝 u] eaMicro d hd U R := by
        have hopen : IsOpen {z : Ed d | ‖z‖ < R / 4} := isOpen_lt continuous_norm continuous_const
        filter_upwards [hopen.mem_nhds hu] with z hz
        exact eaMicroSmooth_eq_eaMicro d hd U hR_pos (le_of_lt hz)
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev i).eq_of_nhds]
      have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (R / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hCi_le : ∀ C_i, C_i ≤ max C1 (max C2 (max C3 C4)) → C_i ≤ D0 / 2 := fun Ci hle => by
        have : 2 * max C1 (max C2 (max C3 C4)) ≤ D0 := le_max_right _ _
        linarith
      interval_cases i
      · exact (hC1 U hR_pos u hu_cb).trans (mul_le_mul_of_nonneg_right (hCi_le C1 (le_max_left _ _)) (zpow_nonneg hR_pos.le _))
      · exact (hC2 U hR_pos u hu_cb).trans (mul_le_mul_of_nonneg_right (hCi_le C2 (le_trans (le_max_left _ _) (le_max_right _ _))) (zpow_nonneg hR_pos.le _))
      · exact (hC3 U hR_pos u hu_cb).trans (mul_le_mul_of_nonneg_right (hCi_le C3 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (zpow_nonneg hR_pos.le _))
      · exact (hC4 U hR_pos u hu_cb).trans (mul_le_mul_of_nonneg_right (hCi_le C4 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (zpow_nonneg hR_pos.le _))
    have hcd_sm : ContDiff ℝ 4 (eaMicroSmooth d hd U R) :=
      (eaMicroSmooth_contDiff d hd U hR_pos).of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    have hsub := iteratedFDeriv_sub_apply
      ((hcd_sm.comp (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).contDiff).of_le
        (by change ((i : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast hi4)).contDiffAt
      ((hcd_sm.comp (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).contDiff).of_le
        (by change ((i : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast hi4)).contDiffAt (x := (x, y))
    change ‖iteratedFDeriv ℝ i ((eaMicroSmooth d hd U R ∘ ContinuousLinearMap.fst ℝ (Ed d) (Ed d)) -
      (eaMicroSmooth d hd U R ∘ ContinuousLinearMap.snd ℝ (Ed d) (Ed d))) (x, y)‖ ≤ _
    rw [hsub]
    have hfst_n : ‖ContinuousLinearMap.fst ℝ (Ed d) (Ed d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simp [Prod.norm_def]
    have hsnd_n : ‖ContinuousLinearMap.snd ℝ (Ed d) (Ed d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simp [Prod.norm_def]
    have h1 : ‖iteratedFDeriv ℝ i (eaMicroSmooth d hd U R ∘ ContinuousLinearMap.fst ℝ (Ed d) (Ed d)) (x, y)‖ ≤
        ‖iteratedFDeriv ℝ i (eaMicroSmooth d hd U R) x‖ := by
      rw [(ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).iteratedFDeriv_comp_right hcd_sm (x, y) (by exact_mod_cast hi4)]
      have hc := (iteratedFDeriv ℝ i (eaMicroSmooth d hd U R) x).norm_compContinuousLinearMap_le
        (fun _ => ContinuousLinearMap.fst ℝ (Ed d) (Ed d))
      have hp : ∏ _a : Fin i, ‖ContinuousLinearMap.fst ℝ (Ed d) (Ed d)‖ ≤ 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hfst_n
      exact hc.trans ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans (mul_one _).le)
    have h2 : ‖iteratedFDeriv ℝ i (eaMicroSmooth d hd U R ∘ ContinuousLinearMap.snd ℝ (Ed d) (Ed d)) (x, y)‖ ≤
        ‖iteratedFDeriv ℝ i (eaMicroSmooth d hd U R) y‖ := by
      rw [(ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).iteratedFDeriv_comp_right hcd_sm (x, y) (by exact_mod_cast hi4)]
      have hc := (iteratedFDeriv ℝ i (eaMicroSmooth d hd U R) y).norm_compContinuousLinearMap_le
        (fun _ => ContinuousLinearMap.snd ℝ (Ed d) (Ed d))
      have hp : ∏ _a : Fin i, ‖ContinuousLinearMap.snd ℝ (Ed d) (Ed d)‖ ≤ 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hsnd_n
      exact hc.trans ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans (mul_one _).le)
    have htri := norm_sub_le
      (iteratedFDeriv ℝ i (eaMicroSmooth d hd U R ∘ ContinuousLinearMap.fst ℝ (Ed d) (Ed d)) (x, y))
      (iteratedFDeriv ℝ i (eaMicroSmooth d hd U R ∘ ContinuousLinearMap.snd ℝ (Ed d) (Ed d)) (x, y))
    linarith [h1.trans (hbd_ea x hx), h2.trans (hbd_ea y hy)]
  have hΦT_bd : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i ΦT (x, y)‖ ≤ (D0 * T⁻¹) ^ i := fun i hi1 hik => by
    have hsm : iteratedFDeriv ℝ i ΦT (x, y) = T⁻¹ • iteratedFDeriv ℝ i Φ (x, y) :=
      iteratedFDeriv_const_smul_apply' (a := T⁻¹) (hΦ_cd.contDiffAt.of_le (by exact_mod_cast (by omega : i ≤ 4)))
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT_pos)]
    have hR_le_T : R ^ (1 - (i : ℤ)) ≤ T ^ (1 - (i : ℤ)) := by
      have hneg : 1 - (i : ℤ) = -((i - 1 : ℕ) : ℤ) := by omega
      rw [hneg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hT_pos _) (pow_le_pow_left₀ hT_pos.le hTR _)
    have hT_pow : T⁻¹ * T ^ (1 - (i : ℤ)) = (T⁻¹) ^ i := by
      calc T⁻¹ * T ^ (1 - (i : ℤ))
          = T ^ (-1 : ℤ) * T ^ (1 - (i : ℤ)) := by rw [zpow_neg_one]
        _ = T ^ (-(i : ℤ)) := by rw [← zpow_add₀ hT_pos.ne']; congr 1; ring
        _ = (T⁻¹) ^ i := by rw [zpow_neg, zpow_natCast, inv_pow]
    have hD_pow : D0 ≤ D0 ^ i := le_self_pow₀ hD0_ge1 (by omega)
    calc T⁻¹ * ‖iteratedFDeriv ℝ i Φ (x, y)‖
        ≤ T⁻¹ * (D0 * R ^ (1 - (i : ℤ))) := mul_le_mul_of_nonneg_left (hΦ_deriv i hi1 (by omega)) (inv_nonneg.mpr hT_pos.le)
      _ ≤ T⁻¹ * (D0 * T ^ (1 - (i : ℤ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_le_T (by positivity)) (inv_nonneg.mpr hT_pos.le)
      _ = D0 * (T⁻¹ * T ^ (1 - (i : ℤ))) := by ring
      _ = D0 * (T⁻¹) ^ i := by rw [hT_pow]
      _ ≤ D0 ^ i * (T⁻¹) ^ i := mul_le_mul_of_nonneg_right hD_pow (by positivity)
      _ = (D0 * T⁻¹) ^ i := (mul_pow _ _ _).symm
  have hcomp := norm_iteratedFDeriv_comp_le hfT_cd hΦT_cd (by exact_mod_cast hk) (x, y) hfT_bd hΦT_bd
  have hfac : (Nat.factorial k : ℝ) ≤ 24 := by
    have : Nat.factorial k ≤ 24 := by interval_cases k <;> decide
    exact_mod_cast this
  have hDk : D0 ^ k ≤ D0 ^ 4 := pow_le_pow_right₀ hD0_ge1 hk
  rw [mul_pow, show (T⁻¹) ^ k = T ^ (-(k : ℤ)) by rw [zpow_neg, zpow_natCast, inv_pow]] at hcomp
  calc ‖iteratedFDeriv ℝ k (fT ∘ ΦT) (x, y)‖
      ≤ (Nat.factorial k : ℝ) * A_f * (D0 ^ k * T ^ (-(k : ℤ))) := hcomp
    _ = ((Nat.factorial k : ℝ) * D0 ^ k) * A_f * T ^ (-(k : ℤ)) := by ring
    _ ≤ (24 * D0 ^ 4) * A_f * T ^ (-(k : ℤ)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hAf) (zpow_nonneg hT_pos.le _)
        exact mul_le_mul hfac hDk (by positivity) (by norm_num)

/-- Exact algebraic decomposition of `E_box_chord - E_box_short_chord` on a box `D`
into finitely many smooth dyadic shells plus one smooth far tail. -/
lemma short_kernel_box_decomp (d : ℕ) (hd : 2 ≤ d)
    (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ} (hR_pos : 0 < R)
    (M : ℕ) (pts : Fin M → Ed d) {c_sep : ℝ} (hc_sep : 0 < c_sep)
    (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖)
    (ρ : ℝ) (z0 : Ed d) {W L : ℝ} (hW_pos : 0 < W) (hL_pos : 0 < L)
    (hbox_R : ‖boxCenter d z0 W‖ + 4 * ((d : ℝ) * W) ≤ R / 4)
    (J_max : ℕ) (ψ : Ed d → Ed d → ℝ)
    (hψ_one : ∀ x ∈ boxSet d z0 W, ∀ y ∈ boxSet d z0 W, ψ x y = 1)
    (hψ_cont : Continuous (Function.uncurry ψ)) :
    E_box_chord d hd U R M pts ρ (boxSet d z0 W) -
      E_box_short_chord d hd U R L M pts ρ (boxSet d z0 W) =
      (∑ j ∈ Finset.range J_max, bivSignedOffDiag d M pts ρ (boxSet d z0 W)
        (fun x y => shellKVec (d + 1) ((d : ℝ) - 1) ((2 * ((2 : ℝ) ^ j * L)) ^ (-2 : ℝ))
          (((2 : ℝ) ^ j * L) ^ (-2 : ℝ)) (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) * ψ x y)) +
        bivSignedOffDiag d M pts ρ (boxSet d z0 W)
          (fun x y => tailKVec (d + 1) ((d : ℝ) - 1) ((2 : ℝ) ^ J_max * L)
            (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) * ψ x y) := by
  have hs_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set zc := boxCenter d z0 W
  set D := boxSet d z0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hD_sub : D ⊆ closedBall zc ((d : ℝ) * W) := boxSet_subset_closedBall d z0 hW_pos.le
  let shKer : ℕ → Ed d → Ed d → ℝ := fun j x y =>
    shellKVec (d + 1) ((d : ℝ) - 1) ((2 * ((2 : ℝ) ^ j * L)) ^ (-2 : ℝ))
      (((2 : ℝ) ^ j * L) ^ (-2 : ℝ)) (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) * ψ x y
  let tlKer : Ed d → Ed d → ℝ := fun x y =>
    tailKVec (d + 1) ((d : ℝ) - 1) ((2 : ℝ) ^ J_max * L)
      (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) * ψ x y
  have hsh_cont : ∀ j : ℕ, Continuous (Function.uncurry (shKer j)) := fun j => by
    have hTj_pos : 0 < (2 : ℝ) ^ j * L := by positivity
    have hcd1 := (shellKVec_contDiff (m := d + 1) (a := (2 * ((2 : ℝ) ^ j * L)) ^ (-2 : ℝ))
      (b := ((2 : ℝ) ^ j * L) ^ (-2 : ℝ)) hs_pos (Real.rpow_pos_of_pos (by positivity) _)
      (by rw [rpow_neg_two_eq_inv_sq (by positivity), rpow_neg_two_eq_inv_sq hTj_pos]
          exact inv_anti₀ (by positivity) (by nlinarith))).continuous
    have hsub : Continuous (fun p : Ed d × Ed d => eaMicroSmooth d hd U R p.1 - eaMicroSmooth d hd U R p.2) :=
      ((eaMicroSmooth_contDiff d hd U hR_pos).continuous.comp continuous_fst).sub
        ((eaMicroSmooth_contDiff d hd U hR_pos).continuous.comp continuous_snd)
    exact (hcd1.comp hsub).mul hψ_cont
  have htl_cont : Continuous (Function.uncurry tlKer) := by
    have hcd1 := (tailKVec_contDiff (m := d + 1) (L := (2 : ℝ) ^ J_max * L) hs_pos (by positivity)).continuous
    have hsub : Continuous (fun p : Ed d × Ed d => eaMicroSmooth d hd U R p.1 - eaMicroSmooth d hd U R p.2) :=
      ((eaMicroSmooth_contDiff d hd U hR_pos).continuous.comp continuous_fst).sub
        ((eaMicroSmooth_contDiff d hd U hR_pos).continuous.comp continuous_snd)
    exact (hcd1.comp hsub).mul hψ_cont
  have hD_fin : volume D < ⊤ := by
    rw [volume_boxSet_ennreal d z0 hW_pos.le]; exact ENNReal.ofReal_lt_top
  have hcont_int : ∀ (f : Ed d → Ed d → ℝ), Continuous (Function.uncurry f) →
      (∀ x ∈ D, IntegrableOn (f x) D volume) ∧
      (∀ y ∈ D, IntegrableOn (fun x => f x y) D volume) ∧
      IntegrableOn (fun x => ∫ y in D, f x y) D volume := fun f hf => by
    obtain ⟨B0, hB0⟩ := ((isCompact_closedBall zc ((d : ℝ) * W)).prod
      (isCompact_closedBall zc ((d : ℝ) * W))).exists_bound_of_continuousOn hf.continuousOn
    have hy_i : ∀ x ∈ D, IntegrableOn (f x) D volume := fun x hx =>
      IntegrableOn.of_bound hD_fin (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (max B0 0) (by filter_upwards [ae_restrict_mem hDm] with y hy
                       exact (hB0 (x, y) ⟨hD_sub hx, hD_sub hy⟩).trans (le_max_left _ _))
    have hx_i : ∀ y ∈ D, IntegrableOn (fun x => f x y) D volume := fun y hy =>
      IntegrableOn.of_bound hD_fin (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (max B0 0) (by filter_upwards [ae_restrict_mem hDm] with x hx
                       exact (hB0 (x, y) ⟨hD_sub hx, hD_sub hy⟩).trans (le_max_left _ _))
    have hprod_i : IntegrableOn (Function.uncurry f) (D ×ˢ D) (volume.prod volume) :=
      IntegrableOn.of_bound (by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hD_fin hD_fin)
        hf.aestronglyMeasurable (max B0 0)
        (by filter_upwards [ae_restrict_mem (hDm.prod hDm)] with p hp
            exact (hB0 p ⟨hD_sub hp.1, hD_sub hp.2⟩).trans (le_max_left _ _))
    have hd_i : IntegrableOn (fun x => ∫ y in D, f x y) D volume := by
      rw [IntegrableOn, ← Measure.prod_restrict] at hprod_i; exact hprod_i.integral_prod_left
    exact ⟨hy_i, hx_i, hd_i⟩
  have hmem_R4 : ∀ x ∈ D, ‖x‖ ≤ R / 4 := fun x hx => by
    have hx' : ‖x - zc‖ ≤ (d : ℝ) * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hx
    have htri : ‖x‖ ≤ ‖x - zc‖ + ‖zc‖ := by simpa [sub_add_cancel] using norm_add_le (x - zc) zc
    have hdW_nn : 0 ≤ (d : ℝ) * W := by positivity
    linarith [hbox_R]
  have hmem_R2 : ∀ x ∈ D, ‖x‖ ≤ R / 2 := fun x hx => by linarith [hmem_R4 x hx, hR_pos]
  obtain ⟨C_int0, _, hC_int0⟩ := integrable_and_integral_rpow_neg_gauss d hd (by norm_num : (0 : ℝ) < 1)
  obtain ⟨hh0_int, hh0_le⟩ := hC_int0 (L := 1) zero_lt_one
  have hrpow_dom : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ (-((d : ℝ) - 1)) ≤
        ((2 : ℝ) ^ (d - 1) * Real.exp ((2 * (d : ℝ) * W) ^ 2)) *
          (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (1 * 1 ^ 2))) := fun x hx y hy hxy => by
    have hbil := (eaMicro_bilipschitz d hd U hR_pos (hmem_R2 x hx) (hmem_R2 y hy)).1
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hxy_hi : ‖x - y‖ ≤ 2 * (d : ℝ) * W := by
      have hx' : ‖x - zc‖ ≤ (d : ℝ) * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hx
      have hy' : ‖y - zc‖ ≤ (d : ℝ) * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hy
      have htri : ‖x - y‖ ≤ ‖x - zc‖ + ‖y - zc‖ := by rw [show x - y = (x - zc) - (y - zc) by abel]; exact norm_sub_le _ _
      linarith
    have hrp : ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ (-((d : ℝ) - 1)) ≤
        ((2 : ℝ) ^ (d - 1)) * ‖x - y‖ ^ (-((d : ℝ) - 1)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hbil (by linarith)
      rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h1
      have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
          show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
          Real.rpow_natCast]
      rwa [h2] at h1
    have hexp1 : 1 ≤ Real.exp ((2 * (d : ℝ) * W) ^ 2) * Real.exp (-(‖x - y‖ ^ 2) / (1 * 1 ^ 2)) := by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have hsq : ‖x - y‖ ^ 2 ≤ (2 * (d : ℝ) * W) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy_hi 2
      simp only [one_pow, mul_one, div_one]; linarith
    calc ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ (-((d : ℝ) - 1))
        ≤ ((2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1))) * 1 := by rw [mul_one]; exact hrp
      _ ≤ ((2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1))) *
            (Real.exp ((2 * (d : ℝ) * W) ^ 2) * Real.exp (-(‖x - y‖ ^ 2) / (1 * 1 ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = ((2 : ℝ) ^ (d - 1) * Real.exp ((2 * (d : ℝ) * W) ^ 2)) *
            (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (1 * 1 ^ 2))) := by ring
  have hrpow_int : ∀ x ∈ D, IntegrableOn (fun y => ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ (-((d : ℝ) - 1))) D volume := by
    intro x hx
    have hdom : IntegrableOn (fun y => ((2 : ℝ) ^ (d - 1) * Real.exp ((2 * (d : ℝ) * W) ^ 2)) *
        (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (1 * 1 ^ 2)))) D volume :=
      ((hh0_int.comp_sub_left x).const_mul _).integrableOn
    have hmeas : AEStronglyMeasurable (fun y => ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ (-((d : ℝ) - 1)))
        (volume.restrict D) := by
      have hm_sm : Measurable (fun y : Ed d => ‖eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y‖ ^ (-((d : ℝ) - 1))) :=
        ((continuous_const.sub (eaMicroSmooth_contDiff d hd U hR_pos).continuous).norm.measurable).pow_const _
      refine hm_sm.aestronglyMeasurable.restrict.congr ?_
      filter_upwards [ae_restrict_mem hDm] with y hy
      rw [eaMicroSmooth_eq_eaMicro d hd U hR_pos (hmem_R4 x hx), eaMicroSmooth_eq_eaMicro d hd U hR_pos (hmem_R4 y hy)]
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem hDm, compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D x)]
      with y hy hne
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hrpow_dom x hx y hy (Ne.symm hne)
  let tailSum : Ed d → Ed d → ℝ := fun x y => (∑ j ∈ Finset.range J_max, shKer j x y) + tlKer x y
  have htail_cont : Continuous (Function.uncurry tailSum) :=
    (continuous_finset_sum_aux hsh_cont (Finset.range J_max)).add htl_cont
  have htail_int := hcont_int tailSum htail_cont
  have hpt_eq : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ (-((d : ℝ) - 1)) =
        shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖ + tailSum x y := fun x hx y hy hxy => by
    have hr_pos : 0 < ‖eaMicro d hd U R x - eaMicro d hd U R y‖ := by
      have h1 := (eaMicro_bilipschitz d hd U hR_pos (hmem_R2 x hx) (hmem_R2 y hy)).1
      have h2 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      linarith
    have hdecomp := shortK_add_tailK hs_pos hL_pos hr_pos
    have htd := tailK_dyadic_decomp hs_pos hL_pos J_max ‖eaMicro d hd U R x - eaMicro d hd U R y‖
    have hts_eq : tailSum x y = tailK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖ := by
      dsimp [tailSum, shKer, tlKer, shellKVec, tailKVec]
      rw [eaMicroSmooth_eq_eaMicro d hd U hR_pos (hmem_R4 x hx),
        eaMicroSmooth_eq_eaMicro d hd U hR_pos (hmem_R4 y hy), hψ_one x hx y hy]
      simp only [mul_one]; exact htd.symm
    rw [hts_eq]; exact hdecomp.symm
  have hshort_int_y : ∀ x ∈ D, IntegrableOn
      (fun y => shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖) D volume := fun x hx => by
    have hae : (fun y => shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖) =ᵐ[volume.restrict D]
        (fun y => ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ (-((d : ℝ) - 1)) - tailSum x y) := by
      filter_upwards [ae_restrict_mem hDm, compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D x)]
        with y hy hne
      linarith [hpt_eq x hx y hy (Ne.symm hne)]
    exact ((hrpow_int x hx).sub (htail_int.1 x hx)).congr hae.symm
  have hshort_int_x : ∀ y ∈ D, IntegrableOn
      (fun x => shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖) D volume := fun y hy => by
    have hsym : (fun x => shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖) =
        (fun x => shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R y - eaMicro d hd U R x‖) := by
      funext x; rw [norm_sub_rev]
    rw [hsym]; exact hshort_int_y y hy
  have hshort_int_d : IntegrableOn
      (fun x => ∫ y in D, shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖) D volume := by
    have h1 : ∀ x ∈ D, |∫ y in D, shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖| ≤
        ((2 : ℝ) ^ (d - 1) * Real.exp ((2 * (d : ℝ) * W) ^ 2)) * (C_int0 * 1) := fun x hx => by
      have hdom_i : IntegrableOn (fun y => ((2 : ℝ) ^ (d - 1) * Real.exp ((2 * (d : ℝ) * W) ^ 2)) *
          (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (1 * 1 ^ 2)))) D volume :=
        ((hh0_int.comp_sub_left x).const_mul _).integrableOn
      have hle_ae : ∀ᵐ y ∂(volume.restrict D),
          ‖shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖‖ ≤
            ((2 : ℝ) ^ (d - 1) * Real.exp ((2 * (d : ℝ) * W) ^ 2)) *
              (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (1 * 1 ^ 2))) := by
        filter_upwards [ae_restrict_mem hDm, compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D x)]
          with y hy hne
        rw [Real.norm_eq_abs, abs_of_nonneg (shortK_nonneg hs_pos hL_pos _)]
        have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
        have hr_pos : 0 < ‖eaMicro d hd U R x - eaMicro d hd U R y‖ := by
          linarith [(eaMicro_bilipschitz d hd U hR_pos (hmem_R2 x hx) (hmem_R2 y hy)).1]
        exact (shortK_le_rpow hs_pos hL_pos hr_pos).trans (hrpow_dom x hx y hy (Ne.symm hne))
      calc |∫ y in D, shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖|
          ≤ ∫ y in D, ‖shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖‖ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun y => shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖)
        _ ≤ ∫ y in D, ((2 : ℝ) ^ (d - 1) * Real.exp ((2 * (d : ℝ) * W) ^ 2)) *
              (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (1 * 1 ^ 2))) :=
            integral_mono_ae (hshort_int_y x hx).norm hdom_i hle_ae
        _ = ((2 : ℝ) ^ (d - 1) * Real.exp ((2 * (d : ℝ) * W) ^ 2)) *
              ∫ y in D, ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (1 * 1 ^ 2)) :=
            integral_const_mul _ _
        _ ≤ ((2 : ℝ) ^ (d - 1) * Real.exp ((2 * (d : ℝ) * W) ^ 2)) * (C_int0 * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∫ y in D, ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (1 * 1 ^ 2))
                ≤ ∫ y : Ed d, ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (1 * 1 ^ 2)) :=
                  setIntegral_le_integral (hh0_int.comp_sub_left x)
                    (Eventually.of_forall fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)
              _ = ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (1 * 1 ^ 2)) :=
                  integral_sub_left_eq_self
                    (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (1 * 1 ^ 2))) volume x
              _ ≤ C_int0 * 1 := hh0_le
    have hmeas_d : AEStronglyMeasurable
        (fun x => ∫ y in D, shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖)
        (volume.restrict D) := by
      let g_sm : Ed d × Ed d → ℝ := fun p =>
        shortK ((d : ℝ) - 1) L ‖eaMicroSmooth d hd U R p.1 - eaMicroSmooth d hd U R p.2‖
      have hjoint : Measurable g_sm :=
        (measurable_shortK hs_pos hL_pos).comp
          (((eaMicroSmooth_contDiff d hd U hR_pos).continuous.comp continuous_fst).sub
            ((eaMicroSmooth_contDiff d hd U hR_pos).continuous.comp continuous_snd)).norm.measurable
      have hsm : AEStronglyMeasurable (fun x => ∫ y in D, g_sm (x, y)) (volume.restrict D) :=
        (hjoint.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D)).aestronglyMeasurable
      refine hsm.congr ?_
      filter_upwards [ae_restrict_mem hDm] with x hx
      refine setIntegral_congr_fun hDm fun y hy => ?_
      dsimp only [g_sm]
      rw [eaMicroSmooth_eq_eaMicro d hd U hR_pos (hmem_R4 x hx), eaMicroSmooth_eq_eaMicro d hd U hR_pos (hmem_R4 y hy)]
    exact IntegrableOn.of_bound hD_fin hmeas_d _ (by
      filter_upwards [ae_restrict_mem hDm] with x hx
      rw [Real.norm_eq_abs]; exact h1 x hx)
  have hinj : ∀ p q : Fin M, pts p ∈ D → pts q ∈ D → p ≠ q → pts p ≠ pts q := fun p q _ _ hpq h => by
    have := hsep p q hpq; rw [h, sub_self, norm_zero] at this; linarith
  have hc_sh := fun j => hcont_int (shKer j) (hsh_cont j)
  have hc_tl := hcont_int tlKer htl_cont
  have hc_sum := hcont_int (fun x y => ∑ j ∈ Finset.range J_max, shKer j x y)
    (continuous_finset_sum_aux hsh_cont (Finset.range J_max))
  have hE_eq : E_box_chord d hd U R M pts ρ D =
      E_box_short_chord d hd U R L M pts ρ D + bivSignedOffDiag d M pts ρ D tailSum := by
    unfold E_box_chord E_box_short_chord
    rw [bivSignedOffDiag_congr (by omega) hDm hpt_eq hinj,
      bivSignedOffDiag_add hshort_int_y htail_int.1 hshort_int_x htail_int.2.1 hshort_int_d htail_int.2.2 hDm]
  have htail_split : bivSignedOffDiag d M pts ρ D tailSum =
      (∑ j ∈ Finset.range J_max, bivSignedOffDiag d M pts ρ D (shKer j)) +
        bivSignedOffDiag d M pts ρ D tlKer := by
    rw [bivSignedOffDiag_add hc_sum.1 hc_tl.1 hc_sum.2.1 hc_tl.2.1 hc_sum.2.2 hc_tl.2.2 hDm,
      bivSignedOffDiag_finset_sum (Finset.range J_max) shKer hDm
        (fun j _ => (hc_sh j).1) (fun j _ => (hc_sh j).2.1) (fun j _ => (hc_sh j).2.2)]
  rw [hE_eq, htail_split]; ring

/-- Derivative bound for the smooth product box cutoff
`ψ(x, y) = radCutEd R_box (x - zc) * radCutEd R_box (y - zc)`. -/
lemma boxCutoff_deriv_bound (d : ℕ) :
    ∃ C_cut > 0, ∀ (zc : Ed d) {R_box T : ℝ}, 0 < T → T ≤ R_box →
      ContDiff ℝ 4 (Function.uncurry fun x y : Ed d => radCutEd R_box (x - zc) * radCutEd R_box (y - zc)) ∧
      (∀ k ≤ 4, ∀ p : Ed d × Ed d,
        ‖iteratedFDeriv ℝ k (Function.uncurry fun x y : Ed d => radCutEd R_box (x - zc) * radCutEd R_box (y - zc)) p‖ ≤
          16 * C_cut ^ 2 * T ^ (-(k : ℤ))) := by
  obtain ⟨C_cut, hC_cut_pos, hC_cut⟩ := radCutEd_iteratedFDeriv_bound d
  refine ⟨C_cut, hC_cut_pos, fun zc {R_box T} hT hTR => ?_⟩
  let ψ1 : Ed d → ℝ := fun x => radCutEd R_box (x - zc)
  have hψ1_cd : ContDiff ℝ 4 ψ1 :=
    ((radCutEd_contDiff R_box).of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
      (contDiff_id.sub contDiff_const)
  have hψ_cd : ContDiff ℝ 4 (Function.uncurry fun x y : Ed d => radCutEd R_box (x - zc) * radCutEd R_box (y - zc)) :=
    (hψ1_cd.comp contDiff_fst).mul (hψ1_cd.comp contDiff_snd)
  refine ⟨hψ_cd, fun k hk p => ?_⟩
  have hpow_le : ∀ (i : ℕ), i ≤ 4 → R_box ^ (-(i : ℤ)) ≤ T ^ (-(i : ℤ)) := fun i _ => by
    simp only [zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos hT i) (pow_le_pow_left₀ hT.le hTR i)
  have h1_bd : ∀ i ≤ 4, ‖iteratedFDeriv ℝ i (ψ1 ∘ ContinuousLinearMap.fst ℝ (Ed d) (Ed d)) p‖ ≤
      C_cut * T ^ (-(i : ℤ)) := fun i hi => by
    rw [(ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).iteratedFDeriv_comp_right hψ1_cd p
      (by change ((i : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast hi)]
    have hc := (iteratedFDeriv ℝ i ψ1 p.1).norm_compContinuousLinearMap_le
      (fun _ => ContinuousLinearMap.fst ℝ (Ed d) (Ed d))
    have hfn : ‖ContinuousLinearMap.fst ℝ (Ed d) (Ed d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [Prod.norm_def]
    have hprod : ∏ _a : Fin i, ‖ContinuousLinearMap.fst ℝ (Ed d) (Ed d)‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hfn
    have hshift : iteratedFDeriv ℝ i ψ1 p.1 = iteratedFDeriv ℝ i (radCutEd R_box) (p.1 - zc) := by
      have : ψ1 = fun z => radCutEd R_box (z + (-zc)) := by funext z; simp [ψ1, sub_eq_add_neg]
      rw [this, iteratedFDeriv_comp_add_right, ← sub_eq_add_neg]
    calc ‖(iteratedFDeriv ℝ i ψ1 p.1).compContinuousLinearMap _‖
        ≤ ‖iteratedFDeriv ℝ i ψ1 p.1‖ * 1 := hc.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
      _ = ‖iteratedFDeriv ℝ i (radCutEd R_box) (p.1 - zc)‖ := by rw [mul_one, hshift]
      _ ≤ C_cut * R_box ^ (-(i : ℤ)) := hC_cut (r := R_box) (by linarith) i hi (p.1 - zc)
      _ ≤ C_cut * T ^ (-(i : ℤ)) := mul_le_mul_of_nonneg_left (hpow_le i hi) hC_cut_pos.le
  have h2_bd : ∀ i ≤ 4, ‖iteratedFDeriv ℝ i (ψ1 ∘ ContinuousLinearMap.snd ℝ (Ed d) (Ed d)) p‖ ≤
      C_cut * T ^ (-(i : ℤ)) := fun i hi => by
    rw [(ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).iteratedFDeriv_comp_right hψ1_cd p
      (by change ((i : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast hi)]
    have hc := (iteratedFDeriv ℝ i ψ1 p.2).norm_compContinuousLinearMap_le
      (fun _ => ContinuousLinearMap.snd ℝ (Ed d) (Ed d))
    have hsn : ‖ContinuousLinearMap.snd ℝ (Ed d) (Ed d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [Prod.norm_def]
    have hprod : ∏ _a : Fin i, ‖ContinuousLinearMap.snd ℝ (Ed d) (Ed d)‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hsn
    have hshift : iteratedFDeriv ℝ i ψ1 p.2 = iteratedFDeriv ℝ i (radCutEd R_box) (p.2 - zc) := by
      have : ψ1 = fun z => radCutEd R_box (z + (-zc)) := by funext z; simp [ψ1, sub_eq_add_neg]
      rw [this, iteratedFDeriv_comp_add_right, ← sub_eq_add_neg]
    calc ‖(iteratedFDeriv ℝ i ψ1 p.2).compContinuousLinearMap _‖
        ≤ ‖iteratedFDeriv ℝ i ψ1 p.2‖ * 1 := hc.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
      _ = ‖iteratedFDeriv ℝ i (radCutEd R_box) (p.2 - zc)‖ := by rw [mul_one, hshift]
      _ ≤ C_cut * R_box ^ (-(i : ℤ)) := hC_cut (r := R_box) (by linarith) i hi (p.2 - zc)
      _ ≤ C_cut * T ^ (-(i : ℤ)) := mul_le_mul_of_nonneg_left (hpow_le i hi) hC_cut_pos.le
  have hmul := norm_iteratedFDeriv_mul_scale4_at (hψ1_cd.comp (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).contDiff)
    (hψ1_cd.comp (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).contDiff)
    hC_cut_pos.le hC_cut_pos.le hT p h1_bd h2_bd hk
  exact hmul.trans_eq (by ring)

/-- `C^4` Gaussian-decay derivative bound for the localized chordal dyadic shell kernel. -/
lemma short_kernel_shell_deriv_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_amp_sh > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 1 ≤ R →
      ∀ (zc : Ed d) {R_box Tj : ℝ}, 1 ≤ Tj → Tj ≤ R_box → ‖zc‖ + 4 * R_box ≤ R / 4 →
      let shK : Ed d → Ed d → ℝ := fun x y =>
        shellKVec (d + 1) ((d : ℝ) - 1) ((2 * Tj) ^ (-2 : ℝ)) (Tj ^ (-2 : ℝ))
          (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) *
          (radCutEd R_box (x - zc) * radCutEd R_box (y - zc))
      ContDiff ℝ 4 (Function.uncurry shK) ∧
      ∀ k ≤ 4, ∀ x y : Ed d,
        ‖iteratedFDeriv ℝ k (Function.uncurry shK) (x, y)‖ ≤
          (C_amp_sh * Tj ^ (-((d : ℝ) - 1))) * Tj ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (32 * Tj ^ 2)) := by
  have hs_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C_cut, hC_cut_pos, hC_cut⟩ := boxCutoff_deriv_bound d
  obtain ⟨C_comp, hC_comp_pos, hC_comp⟩ := norm_iteratedFDeriv_eaMicro_diff_comp d hd
  obtain ⟨Cs0, _, hCs0⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 0 hs_pos
  obtain ⟨Cs1, _, hCs1⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 1 hs_pos
  obtain ⟨Cs2, _, hCs2⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 2 hs_pos
  obtain ⟨Cs3, _, hCs3⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 3 hs_pos
  obtain ⟨Cs4, _, hCs4⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 4 hs_pos
  let C_sh : ℝ := max 1 (max Cs0 (max Cs1 (max Cs2 (max Cs3 Cs4))))
  let C_amp_sh : ℝ := 256 * C_cut ^ 2 * C_comp * C_sh
  refine ⟨C_amp_sh, by positivity, fun U {R} hR1 zc {R_box Tj} hTj1 hTj_box hbox_R => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hTj_pos : 0 < Tj := by linarith
  have hRbox_pos : 0 < R_box := by linarith
  have hTj_R : Tj ≤ R := by linarith [norm_nonneg zc]
  obtain ⟨hψ_cd, hψ_bd⟩ := hC_cut zc hTj_pos hTj_box
  let f_sh : E d → ℝ := shellKVec (d + 1) ((d : ℝ) - 1) ((2 * Tj) ^ (-2 : ℝ)) (Tj ^ (-2 : ℝ))
  have hf_sh_cd : ContDiff ℝ 4 f_sh :=
    (shellKVec_contDiff hs_pos (Real.rpow_pos_of_pos (by positivity) _)
      (by rw [rpow_neg_two_eq_inv_sq (by positivity), rpow_neg_two_eq_inv_sq hTj_pos]
          exact inv_anti₀ (by positivity) (by nlinarith))).of_le le_top
  have hsh_cd : ContDiff ℝ 4 (Function.uncurry fun x y : Ed d =>
      f_sh (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) *
        (radCutEd R_box (x - zc) * radCutEd R_box (y - zc))) :=
    (hf_sh_cd.comp ((((eaMicroSmooth_contDiff d hd U hR_pos).of_le
      (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp contDiff_fst).sub
      (((eaMicroSmooth_contDiff d hd U hR_pos).of_le
      (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp contDiff_snd))).mul hψ_cd
  refine ⟨hsh_cd, fun k hk x y => ?_⟩
  by_cases hout : 2 * R_box < ‖x - zc‖ ∨ 2 * R_box < ‖y - zc‖
  · have hev : Function.uncurry (fun x y : Ed d =>
        f_sh (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) *
          (radCutEd R_box (x - zc) * radCutEd R_box (y - zc))) =ᶠ[𝓝 (x, y)] 0 := by
      rcases hout with hx_out | hy_out
      · have hopen : IsOpen {p : Ed d × Ed d | 2 * R_box < ‖p.1 - zc‖} :=
          isOpen_lt continuous_const (continuous_fst.sub continuous_const).norm
        filter_upwards [hopen.mem_nhds hx_out] with p hp
        simp only [Pi.zero_apply, Function.uncurry]; rw [radCutEd_eq_zero hRbox_pos hp.le]; ring
      · have hopen : IsOpen {p : Ed d × Ed d | 2 * R_box < ‖p.2 - zc‖} :=
          isOpen_lt continuous_const (continuous_snd.sub continuous_const).norm
        filter_upwards [hopen.mem_nhds hy_out] with p hp
        simp only [Pi.zero_apply, Function.uncurry]; rw [radCutEd_eq_zero hRbox_pos hp.le]; ring
    rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev k, norm_zero]
    positivity
  · push Not at hout
    have hxR : ‖x‖ < R / 4 := by
      have htri := norm_add_le (x - zc) zc; rw [sub_add_cancel] at htri
      linarith only [htri, hout.1, hbox_R, hRbox_pos]
    have hyR : ‖y‖ < R / 4 := by
      have htri := norm_add_le (y - zc) zc; rw [sub_add_cancel] at htri
      linarith only [htri, hout.2, hbox_R, hRbox_pos]
    have hbil := (eaMicro_bilipschitz d hd U hR_pos
      (by linarith only [hxR, hR_pos] : ‖x‖ ≤ R / 2)
      (by linarith only [hyR, hR_pos] : ‖y‖ ≤ R / 2)).1
    have hexp_le : Real.exp (-(‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ 2) / (8 * Tj ^ 2)) ≤
        Real.exp (-(‖x - y‖ ^ 2) / (32 * Tj ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hbil 2; ring_nf at h ⊢; linarith only [h]
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      have h32 : ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ 2 * (32 * Tj ^ 2) =
          (4 * ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ 2) * (8 * Tj ^ 2) := by ring
      rw [h32]; exact mul_le_mul_of_nonneg_right (by linarith only [hsq]) (by positivity)
    have hf_sh_bd : ∀ i ≤ 4, ‖iteratedFDeriv ℝ i f_sh (eaMicro d hd U R x - eaMicro d hd U R y)‖ ≤
        (C_sh * Tj ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (32 * Tj ^ 2))) * Tj ^ (-(i : ℤ)) := by
      intro i hi
      have hpow_eq : Tj ^ (-((d : ℝ) - 1) - (i : ℝ)) = Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(i : ℤ)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_add hTj_pos]; congr 1
      have hCsi : ∀ C_i, C_i ≤ C_sh →
          C_i * Tj ^ (-((d : ℝ) - 1) - (i : ℝ)) *
            Real.exp (-(‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ 2) / (8 * Tj ^ 2)) ≤
          (C_sh * Tj ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (32 * Tj ^ 2))) * Tj ^ (-(i : ℤ)) := by
        intro Ci hCi
        rw [hpow_eq]
        calc Ci * (Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(i : ℤ))) *
                Real.exp (-(‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ 2) / (8 * Tj ^ 2))
            ≤ C_sh * (Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(i : ℤ))) *
                Real.exp (-(‖x - y‖ ^ 2) / (32 * Tj ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hCi (by positivity)) hexp_le
                (Real.exp_pos _).le (by positivity)
          _ = _ := by ring
      interval_cases i
      · exact (hCs0 Tj hTj_pos _).trans (hCsi Cs0 (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact (hCs1 Tj hTj_pos _).trans (hCsi Cs1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      · exact (hCs2 Tj hTj_pos _).trans (hCsi Cs2 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
      · exact (hCs3 Tj hTj_pos _).trans (hCsi Cs3 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
      · exact (hCs4 Tj hTj_pos _).trans (hCsi Cs4 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
    have hcomp_bd := hC_comp U hR1 hTj1 hTj_R hf_sh_cd (by positivity) hxR hyR hf_sh_bd
    have hmul := norm_iteratedFDeriv_mul_scale4_at
      (hf_sh_cd.comp ((((eaMicroSmooth_contDiff d hd U hR_pos).of_le
        (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp contDiff_fst).sub
        (((eaMicroSmooth_contDiff d hd U hR_pos).of_le
        (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp contDiff_snd)))
      hψ_cd (by positivity : 0 ≤ C_comp * (C_sh * Tj ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (32 * Tj ^ 2))))
      (by positivity : 0 ≤ 16 * C_cut ^ 2) hTj_pos (x, y)
      (fun i hi => hcomp_bd i hi) (fun i hi => hψ_bd i hi (x, y)) hk
    calc ‖iteratedFDeriv ℝ k (Function.uncurry fun x y : Ed d =>
            f_sh (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) *
              (radCutEd R_box (x - zc) * radCutEd R_box (y - zc))) (x, y)‖
        ≤ 16 * (C_comp * (C_sh * Tj ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (32 * Tj ^ 2)))) *
            (16 * C_cut ^ 2) * Tj ^ (-(k : ℤ)) := hmul
      _ = (C_amp_sh * Tj ^ (-((d : ℝ) - 1))) * Tj ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (32 * Tj ^ 2)) := by
          dsimp [C_amp_sh]; ring

/-- Mixed `(i ≤ 2, j ≤ 2)` derivative bound for the localized far-tail chordal kernel. -/
lemma short_kernel_tail_mix_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_amp_tl > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 1 ≤ R →
      ∀ (zc : Ed d) {R_box L_big : ℝ}, 1 ≤ R_box → R_box ≤ L_big → ‖zc‖ + 4 * R_box ≤ R / 4 →
      let tlK : Ed d → Ed d → ℝ := fun x y =>
        tailKVec (d + 1) ((d : ℝ) - 1) L_big
          (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) *
          (radCutEd R_box (x - zc) * radCutEd R_box (y - zc))
      ContDiff ℝ 4 (Function.uncurry tlK) ∧
      ∀ i ≤ 2, ∀ j ≤ 2, ∀ x y : Ed d,
        ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (tlK x') y) x‖ ≤
          (C_amp_tl * R_box ^ (-((d : ℝ) - 1))) * R_box ^ (-(i : ℤ) - (j : ℤ)) := by
  have hs_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C_cut, hC_cut_pos, hC_cut⟩ := boxCutoff_deriv_bound d
  obtain ⟨C_comp, hC_comp_pos, hC_comp⟩ := norm_iteratedFDeriv_eaMicro_diff_comp d hd
  obtain ⟨Ct0, _, hCt0⟩ := tailKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 0 hs_pos
  obtain ⟨Ct1, _, hCt1⟩ := tailKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 1 hs_pos
  obtain ⟨Ct2, _, hCt2⟩ := tailKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 2 hs_pos
  obtain ⟨Ct3, _, hCt3⟩ := tailKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 3 hs_pos
  obtain ⟨Ct4, _, hCt4⟩ := tailKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 4 hs_pos
  let C_tl : ℝ := max 1 (max Ct0 (max Ct1 (max Ct2 (max Ct3 Ct4))))
  let C_amp_tl : ℝ := 256 * C_cut ^ 2 * C_comp * C_tl
  refine ⟨C_amp_tl, by positivity, fun U {R} hR1 zc {R_box L_big} hRbox1 hRbox_Lb hbox_R => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hRbox_pos : 0 < R_box := by linarith
  have hLb_pos : 0 < L_big := by linarith
  have hRbox_R : R_box ≤ R := by linarith [norm_nonneg zc]
  obtain ⟨hψ_cd, hψ_bd⟩ := hC_cut zc hRbox_pos le_rfl
  let f_tl : E d → ℝ := tailKVec (d + 1) ((d : ℝ) - 1) L_big
  have hf_tl_cd : ContDiff ℝ 4 f_tl :=
    (tailKVec_contDiff hs_pos hLb_pos).of_le le_top
  have htl_cd : ContDiff ℝ 4 (Function.uncurry fun x y : Ed d =>
      f_tl (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) *
        (radCutEd R_box (x - zc) * radCutEd R_box (y - zc))) :=
    (hf_tl_cd.comp ((((eaMicroSmooth_contDiff d hd U hR_pos).of_le
      (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp contDiff_fst).sub
      (((eaMicroSmooth_contDiff d hd U hR_pos).of_le
      (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp contDiff_snd))).mul hψ_cd
  refine ⟨htl_cd, fun i hi j hj x y => ?_⟩
  refine (norm_mixed_le_norm_uncurry htl_cd hi hj x y).trans ?_
  have hk : i + j ≤ 4 := by omega
  by_cases hout : 2 * R_box < ‖x - zc‖ ∨ 2 * R_box < ‖y - zc‖
  · have hev : Function.uncurry (fun x y : Ed d =>
        f_tl (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) *
          (radCutEd R_box (x - zc) * radCutEd R_box (y - zc))) =ᶠ[𝓝 (x, y)] 0 := by
      rcases hout with hx_out | hy_out
      · have hopen : IsOpen {p : Ed d × Ed d | 2 * R_box < ‖p.1 - zc‖} :=
          isOpen_lt continuous_const (continuous_fst.sub continuous_const).norm
        filter_upwards [hopen.mem_nhds hx_out] with p hp
        simp only [Pi.zero_apply, Function.uncurry]; rw [radCutEd_eq_zero hRbox_pos hp.le]; ring
      · have hopen : IsOpen {p : Ed d × Ed d | 2 * R_box < ‖p.2 - zc‖} :=
          isOpen_lt continuous_const (continuous_snd.sub continuous_const).norm
        filter_upwards [hopen.mem_nhds hy_out] with p hp
        simp only [Pi.zero_apply, Function.uncurry]; rw [radCutEd_eq_zero hRbox_pos hp.le]; ring
    rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev (i + j), norm_zero]; positivity
  · push Not at hout
    have hxR : ‖x‖ < R / 4 := by
      have htri := norm_add_le (x - zc) zc; rw [sub_add_cancel] at htri
      linarith only [htri, hout.1, hbox_R, hRbox_pos]
    have hyR : ‖y‖ < R / 4 := by
      have htri := norm_add_le (y - zc) zc; rw [sub_add_cancel] at htri
      linarith only [htri, hout.2, hbox_R, hRbox_pos]
    have hf_tl_bd : ∀ r ≤ 4, ‖iteratedFDeriv ℝ r f_tl (eaMicro d hd U R x - eaMicro d hd U R y)‖ ≤
        (C_tl * R_box ^ (-((d : ℝ) - 1))) * R_box ^ (-(r : ℤ)) := fun r hr => by
      have hpow_le : (L_big + ‖eaMicro d hd U R x - eaMicro d hd U R y‖) ^ (-((d : ℝ) - 1) - (r : ℝ)) ≤
          R_box ^ (-((d : ℝ) - 1)) * R_box ^ (-(r : ℤ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos hRbox_pos
          (show R_box ≤ L_big + ‖eaMicro d hd U R x - eaMicro d hd U R y‖ by
            linarith [hRbox_Lb, norm_nonneg (eaMicro d hd U R x - eaMicro d hd U R y)])
          (show -((d : ℝ) - 1) - (r : ℝ) ≤ 0 by linarith [hs_pos, (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))])
        rw [← Real.rpow_intCast, ← Real.rpow_add hRbox_pos]
        convert h1 using 2; push_cast; ring
      have hCti : ∀ C_i, C_i ≤ C_tl →
          C_i * (L_big + ‖eaMicro d hd U R x - eaMicro d hd U R y‖) ^ (-((d : ℝ) - 1) - (r : ℝ)) ≤
            (C_tl * R_box ^ (-((d : ℝ) - 1))) * R_box ^ (-(r : ℤ)) := fun Ci hCi => by
        calc Ci * (L_big + ‖eaMicro d hd U R x - eaMicro d hd U R y‖) ^ (-((d : ℝ) - 1) - (r : ℝ))
            ≤ C_tl * (R_box ^ (-((d : ℝ) - 1)) * R_box ^ (-(r : ℤ))) :=
              mul_le_mul hCi hpow_le (Real.rpow_nonneg (by positivity) _) (by positivity)
          _ = _ := by ring
      interval_cases r
      · exact (hCt0 L_big hLb_pos _).trans (hCti Ct0 (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact (hCt1 L_big hLb_pos _).trans (hCti Ct1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      · exact (hCt2 L_big hLb_pos _).trans (hCti Ct2 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
      · exact (hCt3 L_big hLb_pos _).trans (hCti Ct3 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
      · exact (hCt4 L_big hLb_pos _).trans (hCti Ct4 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
    have hcomp_bd := hC_comp U hR1 hRbox1 hRbox_R hf_tl_cd (by positivity) hxR hyR hf_tl_bd
    have hmul := norm_iteratedFDeriv_mul_scale4_at
      (hf_tl_cd.comp ((((eaMicroSmooth_contDiff d hd U hR_pos).of_le
        (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp contDiff_fst).sub
        (((eaMicroSmooth_contDiff d hd U hR_pos).of_le
        (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp contDiff_snd)))
      hψ_cd (by positivity : 0 ≤ C_comp * (C_tl * R_box ^ (-((d : ℝ) - 1))))
      (by positivity : 0 ≤ 16 * C_cut ^ 2) hRbox_pos (x, y)
      (fun r hr => hcomp_bd r hr) (fun r hr => hψ_bd r hr (x, y)) hk
    have hpow_z : R_box ^ (-((i + j : ℕ) : ℤ)) = R_box ^ (-(i : ℤ) - (j : ℤ)) := by
      congr 1; push_cast; ring
    rw [hpow_z] at hmul
    calc ‖iteratedFDeriv ℝ (i + j) (Function.uncurry fun x y : Ed d =>
            f_tl (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) *
              (radCutEd R_box (x - zc) * radCutEd R_box (y - zc))) (x, y)‖
        ≤ 16 * (C_comp * (C_tl * R_box ^ (-((d : ℝ) - 1)))) * (16 * C_cut ^ 2) *
            R_box ^ (-(i : ℤ) - (j : ℤ)) := hmul
      _ = (C_amp_tl * R_box ^ (-((d : ℝ) - 1))) * R_box ^ (-(i : ℤ) - (j : ℤ)) := by
          dsimp [C_amp_tl]; ring

/-- Algebraic cleanup for a single dyadic shell bound inside `short_kernel_truncation`. -/
private lemma short_kernel_shell_alg {d : ℕ} (hd : 2 ≤ d)
    {C_dec C_amp_sh K_log W Tj : ℝ}
    (hC_dec : 0 < C_dec) (hC_amp : 0 < C_amp_sh) (hW1 : 1 ≤ W) (hTj1 : 1 ≤ Tj) (hTj_dW : Tj ≤ (d : ℝ) * W)
    (hlog_dW : Real.log (2 * ((d : ℝ) * W)) ≤ K_log * Real.log (2 * W))
    (h1_le_log_sq : 1 ≤ (1 / (Real.log 2) ^ 2) * (Real.log (2 * W)) ^ 2) :
    C_dec * ((C_amp_sh * Tj ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ d * Tj ^ (d - 2) * (Real.log (2 * Tj)) ^ 2 +
        (C_amp_sh * Tj ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ d) ≤
      C_dec * C_amp_sh * ((d : ℝ) ^ d * (K_log ^ 2 + 1 / (Real.log 2) ^ 2)) *
        W ^ d * Tj⁻¹ * (Real.log (2 * W)) ^ 2 := by
  have hTj_pos : 0 < Tj := by linarith
  have hW_pos : 0 < W := by linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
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
    rw [← mul_pow]
    exact sq_le_sq' (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Tj)]) (h1.trans hlog_dW)
  calc C_dec * ((C_amp_sh * Tj ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ d * Tj ^ (d - 2) * (Real.log (2 * Tj)) ^ 2 +
          (C_amp_sh * Tj ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ d)
      = C_dec * C_amp_sh * (d : ℝ) ^ d * W ^ d *
          ((Tj ^ (-((d : ℝ) - 1)) * Tj ^ (d - 2)) * (Real.log (2 * Tj)) ^ 2 + Tj ^ (-((d : ℝ) - 1))) := by
        rw [mul_pow]; ring
    _ ≤ C_dec * C_amp_sh * (d : ℝ) ^ d * W ^ d *
          (Tj⁻¹ * (K_log ^ 2 * (Real.log (2 * W)) ^ 2) +
            Tj⁻¹ * ((1 / (Real.log 2) ^ 2) * (Real.log (2 * W)) ^ 2)) := by
        rw [hT_pow1]
        have hnn : 0 ≤ C_dec * C_amp_sh * (d : ℝ) ^ d * W ^ d :=
          mul_nonneg (mul_nonneg (mul_nonneg hC_dec.le hC_amp.le) (pow_nonneg hd_pos.le d)) (pow_nonneg hW_pos.le d)
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hlog_Tj (inv_nonneg.mpr hTj_pos.le))
          (hT_pow2.trans (le_mul_of_one_le_right (inv_nonneg.mpr hTj_pos.le) h1_le_log_sq))) hnn
    _ = C_dec * C_amp_sh * ((d : ℝ) ^ d * (K_log ^ 2 + 1 / (Real.log 2) ^ 2)) *
          W ^ d * Tj⁻¹ * (Real.log (2 * W)) ^ 2 := by ring

/-- Algebraic cleanup for the far-tail bound inside `short_kernel_truncation`. -/
private lemma short_kernel_tail_alg {d : ℕ} (hd : 2 ≤ d)
    {C14l C_amp_tl K_log W L : ℝ}
    (hC14l : 0 < C14l) (hC_amp : 0 < C_amp_tl) (hL1 : 1 ≤ L) (hLW : L ≤ W)
    (hlog_dW : Real.log (2 * ((d : ℝ) * W)) ≤ K_log * Real.log (2 * W))
    (h1_le_log_sq : 1 ≤ (1 / (Real.log 2) ^ 2) * (Real.log (2 * W)) ^ 2) :
    C14l * (C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (2 * d - 2) *
        (Real.log (2 * ((d : ℝ) * W))) ^ 2 +
        C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ d) ≤
      C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2) *
        W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by
  have hL_pos : 0 < L := by linarith
  have hW_pos : 0 < W := by linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdW_pos : 0 < (d : ℝ) * W := mul_pos hd_pos hW_pos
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
    have hWL : 1 ≤ W * L⁻¹ := by rw [← div_eq_mul_inv, one_le_div hL_pos]; exact hLW
    exact le_mul_of_one_le_right (pow_nonneg hW_pos.le _) hWL
  have hdW_le_pow : (d : ℝ) * W ≤ ((d : ℝ) * W) ^ (d - 1) := le_self_pow₀ (by nlinarith) (by omega)
  have hlog_sq : (Real.log (2 * ((d : ℝ) * W))) ^ 2 ≤ K_log ^ 2 * (Real.log (2 * W)) ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (by linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 2 * ((d : ℝ) * W))]) hlog_dW
  have hnn1 : 0 ≤ ((d : ℝ) * W) ^ (d - 1) := pow_nonneg hdW_pos.le (d - 1)
  have hnn2 : 0 ≤ C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC14l.le hC_amp.le) (pow_nonneg hd_pos.le (d - 1)))
      (add_nonneg (sq_nonneg _) (div_nonneg zero_le_one (sq_nonneg _)))
  calc C14l * (C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (2 * d - 2) *
          (Real.log (2 * ((d : ℝ) * W))) ^ 2 +
          C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ d)
      = C14l * C_amp_tl * ((((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (2 * d - 2)) *
          (Real.log (2 * ((d : ℝ) * W))) ^ 2 +
          (((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ d)) := by ring
    _ = C14l * C_amp_tl * (((d : ℝ) * W) ^ (d - 1) * (Real.log (2 * ((d : ℝ) * W))) ^ 2 + (d : ℝ) * W) := by
        rw [hpow_alg1, hpow_alg2]
    _ ≤ C14l * C_amp_tl * (((d : ℝ) * W) ^ (d - 1) * (K_log ^ 2 * (Real.log (2 * W)) ^ 2) +
          ((d : ℝ) * W) ^ (d - 1) * ((1 / (Real.log 2) ^ 2) * (Real.log (2 * W)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hlog_sq hnn1)
          (hdW_le_pow.trans (le_mul_of_one_le_right hnn1 h1_le_log_sq)))
          (mul_nonneg hC14l.le hC_amp.le)
    _ = C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2) *
          W ^ (d - 1) * (Real.log (2 * W)) ^ 2 := by rw [mul_pow]; ring
    _ ≤ C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2) *
          (W ^ d * L⁻¹) * (Real.log (2 * W)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_rel hnn2) (sq_nonneg _)
    _ = C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2) *
          W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by ring

/-- **Eq. (15)** Short-kernel truncation bound for any separated configuration satisfying `CoarseCountHyp`. -/
theorem short_kernel_truncation (d : ℕ) (hd : 2 ≤ d)
    {c_sep ρ C12 : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hC12 : 0 < C12) :
    ∃ C15 > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 1 ≤ R →
      ∀ (M : ℕ) (pts : Fin M → Ed d),
        (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
        ∀ (R_dom R_max : ℝ), 1 ≤ R_max →
        CoarseCountHyp d M pts ρ R_dom R_max C12 →
        ∀ (z0 : Ed d) {W L : ℝ},
          1 ≤ L → L ≤ W → (d : ℝ) * W ≤ R_max →
          ‖boxCenter d z0 W‖ + 6 * ((d : ℝ) * W) ≤ R_dom →
          ‖boxCenter d z0 W‖ + 4 * ((d : ℝ) * W) ≤ R / 4 →
          |E_box_chord d hd U R M pts ρ (boxSet d z0 W) -
            E_box_short_chord d hd U R L M pts ρ (boxSet d z0 W)| ≤
            C15 * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C_dec, hC_dec_pos, hC_dec⟩ := biv_decay_kernel_bound d hd (2 * d) hc_sep hρ hC12 (by norm_num : (0 : ℝ) < 32)
  obtain ⟨C14l, hC14l_pos, hC14l⟩ := bivariate_kernel_bound_trunc_large d hd (2 * d) hc_sep hρ hC12
  obtain ⟨C_amp_sh, hC_amp_sh_pos, hC_amp_sh⟩ := short_kernel_shell_deriv_bound d hd
  obtain ⟨C_amp_tl, hC_amp_tl_pos, hC_amp_tl⟩ := short_kernel_tail_mix_bound d hd
  let K_log : ℝ := 1 + Real.log (d : ℝ) / Real.log 2
  let C_box_log : ℝ := (d : ℝ) ^ d * (K_log ^ 2 + 1 / (Real.log 2) ^ 2)
  let C15 : ℝ := 2 * C_dec * C_amp_sh * C_box_log + C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKlog_pos : 0 < K_log := by dsimp [K_log]; positivity
  refine ⟨C15, by positivity, fun U {R} hR1 M pts hsep R_dom R_max hR_max hC z0 {W L}
      hL1 hLW hdW_Rmax hdom hbox_R => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hW_pos : 0 < W := by linarith
  have hL_pos : 0 < L := by linarith
  have hW1 : 1 ≤ W := by linarith
  let zc : Ed d := boxCenter d z0 W
  let D : Set (Ed d) := boxSet d z0 W
  have hD_sub : D ⊆ Metric.closedBall zc ((d : ℝ) * W) := boxSet_subset_closedBall d z0 hW_pos.le
  have hD_poly : D = PolyRegion d (2 * d) (boxNormals d) (boxOffsets d z0 W) (boxClosed d) :=
    boxSet_eq_polyRegion d z0 W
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
    have hceil_lt : (Nat.ceil ((d : ℝ) * W / L) : ℝ) < (d : ℝ) * W / L + 1 :=
      Nat.ceil_lt_add_one (by positivity)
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
      rw [Nat.cast_sub hge1, Nat.cast_one] at h1r
      push_cast at h1r; linarith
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
  have hdiff_eq : E_box_chord d hd U R M pts ρ D - E_box_short_chord d hd U R L M pts ρ D =
      (∑ j ∈ Finset.range J_max, bivSignedOffDiag d M pts ρ D (shKer j)) +
        bivSignedOffDiag d M pts ρ D tlKer :=
    short_kernel_box_decomp d hd U hR_pos M pts hc_sep hsep ρ z0 hW_pos hL_pos hbox_R J_max ψ hψ_one hψ_cont
  have hsh_bd : ∀ j ∈ Finset.range J_max,
      |bivSignedOffDiag d M pts ρ D (shKer j)| ≤
        C_dec * C_amp_sh * C_box_log * W ^ d * ((2 : ℝ) ^ j * L)⁻¹ * (Real.log (2 * W)) ^ 2 := fun j hj => by
    let Tj : ℝ := (2 : ℝ) ^ j * L
    have hTj_pos : 0 < Tj := by positivity
    have hTj1 : 1 ≤ Tj := by have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith
    have hTj_dW : Tj ≤ (d : ℝ) * W := hJ_lt j (Finset.mem_range.mp hj)
    obtain ⟨hsh_cd_j, hsh_deriv⟩ := hC_amp_sh U hR1 zc hTj1 hTj_dW hbox_R
    have hbiv := hC_dec M pts hsep R_dom R_max hR_max hC (boxNormals d) (norm_boxNormals d)
      (boxOffsets d z0 W) (boxClosed d) zc Tj ((d : ℝ) * W) (C_amp_sh * Tj ^ (-((d : ℝ) - 1)))
      hTj1 (by nlinarith) hdW_Rmax hdom (by positivity) (by rw [← hD_poly]; exact hD_sub)
      (shKer j) hsh_cd_j hsh_deriv
    rw [← hD_poly] at hbiv
    exact hbiv.trans (short_kernel_shell_alg hd hC_dec_pos hC_amp_sh_pos hW1 hTj1 hTj_dW hlog_dW h1_le_log_sq)
  have htl_bd : |bivSignedOffDiag d M pts ρ D tlKer| ≤
      C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2) *
        W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by
    obtain ⟨htl_cd, htl_mix⟩ := hC_amp_tl U hR1 zc (by nlinarith) hJ_ge hbox_R
    have hbiv := hC14l M pts hsep R_dom R_max hR_max hC (boxNormals d) (norm_boxNormals d)
      (boxOffsets d z0 W) (boxClosed d) zc ((d : ℝ) * W) ((d : ℝ) * W)
      (C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)))
      (by nlinarith) le_rfl hdW_Rmax hdom (by positivity) (by rw [← hD_poly]; exact hD_sub)
      tlKer htl_cd htl_mix
    rw [← hD_poly] at hbiv
    exact hbiv.trans (short_kernel_tail_alg hd hC14l_pos hC_amp_tl_pos hL1 hLW hlog_dW h1_le_log_sq)
  -- Sum the geometric series over `j < J_max` and combine with `htl_bd`!
  have hgeom : ∑ j ∈ Finset.range J_max, ((2 : ℝ) ^ j * L)⁻¹ ≤ 2 * L⁻¹ := by
    have hrew : ∀ j : ℕ, ((2 : ℝ) ^ j * L)⁻¹ = L⁻¹ * ((1 / 2 : ℝ) ^ j) := fun j => by
      rw [mul_inv, one_div, inv_pow, mul_comm]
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
      _ ≤ ∑ j ∈ Finset.range J_max,
            C_dec * C_amp_sh * C_box_log * W ^ d * ((2 : ℝ) ^ j * L)⁻¹ * (Real.log (2 * W)) ^ 2 :=
          Finset.sum_le_sum hsh_bd
      _ = (C_dec * C_amp_sh * C_box_log * W ^ d * (Real.log (2 * W)) ^ 2) *
            ∑ j ∈ Finset.range J_max, ((2 : ℝ) ^ j * L)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (C_dec * C_amp_sh * C_box_log * W ^ d * (Real.log (2 * W)) ^ 2) * (2 * L⁻¹) :=
          mul_le_mul_of_nonneg_left hgeom
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_dec_pos.le hC_amp_sh_pos.le) hCbox_nn)
              (pow_nonneg hW_pos.le d)) (sq_nonneg _))
      _ = 2 * C_dec * C_amp_sh * C_box_log * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by ring
  rw [hdiff_eq]
  have htri := abs_add_le (∑ j ∈ Finset.range J_max, bivSignedOffDiag d M pts ρ D (shKer j))
    (bivSignedOffDiag d M pts ρ D tlKer)
  dsimp [C15]; linarith

/-- Replacing chord distance with flat chart differential `chartDist u0` in the short-kernel energy
costs at most `O((W / R) * W^d * L)`. -/
theorem chord_vs_flat_short_energy (d : ℕ) (hd : 2 ≤ d)
    {c_sep ρ : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) :
    ∃ C_fl > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 1 ≤ R →
      ∀ (M : ℕ) (pts : Fin M → Ed d),
        (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
        ∀ (z0 : Ed d) {W L : ℝ},
          1 ≤ W → 1 ≤ L →
          let u0 := R⁻¹ • boxCenter d z0 W
          ‖u0‖ ≤ 1 / 8 → ‖chartDist d hd u0 - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 →
          2 * ((d : ℝ) * W) ≤ R / 8 →
          |E_box_short_chord d hd U R L M pts ρ (boxSet d z0 W) -
            H_box d L (chartDist d hd u0) M pts ρ (boxSet d z0 W)| ≤
            C_fl * (W / R) * W ^ d * L := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨C_ch, hC_ch_pos, hC_ch⟩ := eaMicro_chord_norm_approx d hd
  obtain ⟨C_sd, hC_sd_pos, hC_sd⟩ := shortK_deriv_gauss_bound ((d : ℝ) - 1) hs_pos
  obtain ⟨C_abs, hC_abs_pos, hC_abs⟩ := abs_bivSignedOffDiag_gauss_rpow_le d hd hc_sep hρ (by norm_num : (0 : ℝ) < 8)
  obtain ⟨C_int0, _, hC_int0⟩ := integrable_and_integral_rpow_neg_gauss d hd (by norm_num : (0 : ℝ) < 8)
  let C_pt : ℝ := 2 * C_sd * (2 : ℝ) ^ (d - 1) * C_ch * (d : ℝ)
  refine ⟨C_abs * C_pt, by positivity, fun U {R} hR1 M pts hsep z0 {W L} hW1 hL1 => ?_⟩
  intro u0 hu0_le hA_close h2dW
  have hR_pos : 0 < R := by linarith
  have hW_pos : 0 < W := by linarith
  have hL_pos : 0 < L := by linarith
  let zc : Ed d := boxCenter d z0 W
  let D : Set (Ed d) := boxSet d z0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hD_sub : D ⊆ Metric.closedBall zc ((d : ℝ) * W) := boxSet_subset_closedBall d z0 hW_pos.le
  have hu0_R : R • u0 = zc := smul_inv_smul₀ hR_pos.ne' zc
  let A : Ed d →L[ℝ] Ed d := chartDist d hd u0
  let g_ch : Ed d → Ed d → ℝ := fun x y => shortK ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖
  let g_fl : Ed d → Ed d → ℝ := fun x y => shortK ((d : ℝ) - 1) L ‖A (x - y)‖
  -- Bilipschitz bounds for `A = chartDist u0`
  have hA_bilip : ∀ v : Ed d, (3 / 4 : ℝ) * ‖v‖ ≤ ‖A v‖ ∧ ‖A v‖ ≤ (5 / 4 : ℝ) * ‖v‖ := fun v => by
    have hdiff : ‖A v - v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
      have := (A - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v
      simpa using this.trans (mul_le_mul_of_nonneg_right hA_close (norm_nonneg v))
    have h1 : ‖v‖ - ‖A v‖ ≤ ‖A v - v‖ := by simpa [norm_sub_rev] using norm_sub_norm_le v (A v)
    have h2 : ‖A v‖ - ‖v‖ ≤ ‖A v - v‖ := norm_sub_norm_le (A v) v
    exact ⟨by linarith, by linarith⟩
  -- Pointwise MVT bound on `|g_ch x y - g_fl x y|` for `x, y ∈ D`, `x ≠ y`!
  have hpt_bd : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      |g_ch x y - g_fl x y| ≤
        (C_pt * (W / R)) * ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by
    intro x hx y hy hxy
    have hx_zc : ‖x - R • u0‖ ≤ (d : ℝ) * W := by rw [hu0_R]; simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hx
    have hy_zc : ‖y - R • u0‖ ≤ (d : ℝ) * W := by rw [hu0_R]; simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hy
    have hxR : ‖x‖ ≤ R / 2 := by
      have htri : ‖x‖ ≤ ‖x - R • u0‖ + ‖R • u0‖ := by simpa [sub_add_cancel] using norm_add_le (x - R • u0) (R • u0)
      have hRu : ‖R • u0‖ ≤ R / 8 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]; nlinarith [hu0_le]
      linarith
    have hyR : ‖y‖ ≤ R / 2 := by
      have htri : ‖y‖ ≤ ‖y - R • u0‖ + ‖R • u0‖ := by simpa [sub_add_cancel] using norm_add_le (y - R • u0) (R • u0)
      have hRu : ‖R • u0‖ ≤ R / 8 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]; nlinarith [hu0_le]
      linarith
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set r1 : ℝ := ‖eaMicro d hd U R x - eaMicro d hd U R y‖
    set r2 : ℝ := ‖A (x - y)‖
    have hr1_lo : (1 / 2 : ℝ) * ‖x - y‖ ≤ r1 := (eaMicro_bilipschitz d hd U hR_pos hxR hyR).1
    have hr2_lo : (1 / 2 : ℝ) * ‖x - y‖ ≤ r2 := by linarith [(hA_bilip (x - y)).1]
    have hr_diff : |r1 - r2| ≤ C_ch * ((d : ℝ) * W / R) * ‖x - y‖ :=
      hC_ch U u0 x y hR_pos (by positivity : 0 < (d : ℝ) * W) hu0_le
        (by nlinarith [hd_pos, hW_pos]) (by nlinarith [hd_pos, hW_pos]) h2dW
    let lo : ℝ := min r1 r2
    let hi : ℝ := max r1 r2
    have hlo_ge : (1 / 2 : ℝ) * ‖x - y‖ ≤ lo := le_min hr1_lo hr2_lo
    have hlo_pos : 0 < lo := by linarith
    have hmvt : |shortK ((d : ℝ) - 1) L r1 - shortK ((d : ℝ) - 1) L r2| ≤
        (2 * C_sd * (2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1) - 1) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) * |r1 - r2| := by
      have hbound_d : ∀ r ∈ Icc lo hi, ‖deriv (shortK ((d : ℝ) - 1) L) r‖ ≤
          2 * C_sd * (2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1) - 1) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by
        intro r hr
        have hr_pos : 0 < r := lt_of_lt_of_le hlo_pos hr.1
        have hr_ge : (1 / 2 : ℝ) * ‖x - y‖ ≤ r := hlo_ge.trans hr.1
        have hsd := hC_sd L hL_pos r hr_pos
        rw [Real.norm_eq_abs]
        have h1 : |deriv (shortK ((d : ℝ) - 1) L) r| = |r * deriv (shortK ((d : ℝ) - 1) L) r| / r := by
          rw [abs_mul, abs_of_pos hr_pos, mul_div_cancel_left₀ _ hr_pos.ne']
        rw [h1]
        have hrp_le : r ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1)) := by
          have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hr_ge (by linarith)
          rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h
          have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
              show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
              Real.rpow_natCast]
          rwa [h2] at h
        have hexp_le : Real.exp (-(r ^ 2) / (2 * L ^ 2)) ≤ Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq : (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ r ^ 2 := by
            have h := pow_le_pow_left₀ (by positivity) hr_ge 2; ring_nf at h ⊢; linarith
          rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
          have h8 : r ^ 2 * (8 * L ^ 2) = (4 * r ^ 2) * (2 * L ^ 2) := by ring
          rw [h8]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hinv_r : r⁻¹ ≤ 2 * ‖x - y‖⁻¹ := by
          have := inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2) * ‖x - y‖) hr_ge
          rwa [mul_inv, one_div, inv_inv] at this
        have hrpow_sub1 : ‖x - y‖ ^ (-((d : ℝ) - 1)) * ‖x - y‖⁻¹ = ‖x - y‖ ^ (-((d : ℝ) - 1) - 1) := by
          rw [← Real.rpow_neg_one ‖x - y‖, ← Real.rpow_add hxy_pos]; congr 1
        calc |r * deriv (shortK ((d : ℝ) - 1) L) r| / r
            ≤ (C_sd * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2))) * r⁻¹ := by
              rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hsd (inv_nonneg.mpr hr_pos.le)
          _ ≤ (C_sd * ((2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1))) *
                Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) * (2 * ‖x - y‖⁻¹) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrp_le hC_sd_pos.le) hexp_le
                (Real.exp_pos _).le (by positivity)) hinv_r (inv_nonneg.mpr hr_pos.le) (by positivity)
          _ = 2 * C_sd * (2 : ℝ) ^ (d - 1) * (‖x - y‖ ^ (-((d : ℝ) - 1)) * ‖x - y‖⁻¹) *
                Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by ring
          _ = 2 * C_sd * (2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1) - 1) *
                Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by rw [hrpow_sub1]
      have hdiff_Icc : ∀ r ∈ Icc lo hi, DifferentiableAt ℝ (shortK ((d : ℝ) - 1) L) r := fun r hr =>
        (hasDerivAt_shortK hs_pos hL_pos (lt_of_lt_of_le hlo_pos hr.1)).differentiableAt
      have hlip := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_Icc hbound_d (convex_Icc lo hi)
        (show r2 ∈ Icc lo hi from ⟨min_le_right _ _, le_max_right _ _⟩)
        (show r1 ∈ Icc lo hi from ⟨min_le_left _ _, le_max_left _ _⟩)
      simpa [Real.norm_eq_abs] using hlip
    have hmul_pow : ‖x - y‖ ^ (-((d : ℝ) - 1) - 1) * ‖x - y‖ = ‖x - y‖ ^ (-((d : ℝ) - 1)) := by
      rw [← Real.rpow_add_one hxy_pos.ne']; congr 1; ring
    calc |g_ch x y - g_fl x y|
        ≤ (2 * C_sd * (2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1) - 1) *
            Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) * (C_ch * ((d : ℝ) * W / R) * ‖x - y‖) :=
          hmvt.trans (mul_le_mul_of_nonneg_left hr_diff (by positivity))
      _ = (C_pt * (W / R)) * (‖x - y‖ ^ (-((d : ℝ) - 1) - 1) * ‖x - y‖) *
            Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by dsimp [C_pt]; ring
      _ = (C_pt * (W / R)) * ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by
          rw [hmul_pow]
  -- Apply `bivSignedOffDiag_sub` + `abs_bivSignedOffDiag_gauss_rpow_le`!
  classical
  obtain ⟨hh_int, hh_le⟩ := hC_int0 hL_pos
  have hsh_meas : Measurable (shortK ((d : ℝ) - 1) L) := measurable_shortK hs_pos hL_pos
  obtain ⟨C_sg, hC_sg_pos, hC_sg⟩ := shortK_gauss_bound ((d : ℝ) - 1) hs_pos
  have hg_int : ∀ (f : Ed d → Ed d → ℝ),
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → |f x y| ≤ (C_sg * (2 : ℝ) ^ (d - 1)) *
        ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) →
      Measurable (Function.uncurry fun x y : Ed d => if x ∈ D ∧ y ∈ D then f x y else 0) →
      (∀ x ∈ D, IntegrableOn (f x) D volume) ∧
      (∀ y ∈ D, IntegrableOn (fun x => f x y) D volume) ∧
      IntegrableOn (fun x => ∫ y in D, f x y) D volume := fun f hf_bd hf_m => by
    have hD_fin : volume D < ⊤ := by rw [volume_boxSet_ennreal d z0 hW_pos.le]; exact ENNReal.ofReal_lt_top
    have hmy : ∀ x ∈ D, AEStronglyMeasurable (f x) (volume.restrict D) := fun x hx => by
      have hm : AEStronglyMeasurable (fun y => if x ∈ D ∧ y ∈ D then f x y else 0) (volume.restrict D) :=
        (hf_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
      refine hm.congr ?_
      filter_upwards [ae_restrict_mem hDm] with y hy
      simp [hx, hy]
    have hmx : ∀ y ∈ D, AEStronglyMeasurable (fun x => f x y) (volume.restrict D) := fun y hy => by
      have hm : AEStronglyMeasurable (fun x => if x ∈ D ∧ y ∈ D then f x y else 0) (volume.restrict D) :=
        (hf_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict
      refine hm.congr ?_
      filter_upwards [ae_restrict_mem hDm] with x hx
      simp [hx, hy]
    have hy_i : ∀ x ∈ D, IntegrableOn (f x) D volume := fun x hx => by
      have hdom := ((hh_int.comp_sub_left x).const_mul (C_sg * (2 : ℝ) ^ (d - 1))).integrableOn (s := D)
      refine hdom.mono' (hmy x hx) ?_
      filter_upwards [ae_restrict_mem hDm, compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D x)]
        with y hy hne
      rw [Real.norm_eq_abs]; simpa [mul_assoc] using hf_bd x hx y hy (Ne.symm hne)
    have hx_i : ∀ y ∈ D, IntegrableOn (fun x => f x y) D volume := fun y hy => by
      have hdom := ((hh_int.comp_sub_right y).const_mul (C_sg * (2 : ℝ) ^ (d - 1))).integrableOn (s := D)
      refine hdom.mono' (hmx y hy) ?_
      filter_upwards [ae_restrict_mem hDm, compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D y)]
        with x hx hne
      rw [Real.norm_eq_abs]; simpa [mul_assoc] using hf_bd x hx y hy hne
    have hd_i : IntegrableOn (fun x => ∫ y in D, f x y) D volume := by
      have hsm : AEStronglyMeasurable
          (fun x => ∫ y in D, Function.uncurry (fun x y => if x ∈ D ∧ y ∈ D then f x y else 0) (x, y))
          (volume.restrict D) :=
        (hf_m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D)).aestronglyMeasurable
      have hmd : AEStronglyMeasurable (fun x => ∫ y in D, f x y) (volume.restrict D) := by
        refine hsm.congr ?_
        filter_upwards [ae_restrict_mem hDm] with x hx
        refine setIntegral_congr_fun hDm fun y hy => by simp [Function.uncurry, hx, hy]
      refine IntegrableOn.of_bound hD_fin hmd ((C_sg * (2 : ℝ) ^ (d - 1)) * (C_int0 * L)) ?_
      filter_upwards [ae_restrict_mem hDm] with x hx
      rw [Real.norm_eq_abs]
      have hdom := ((hh_int.comp_sub_left x).const_mul (C_sg * (2 : ℝ) ^ (d - 1))).integrableOn (s := D)
      calc |∫ y in D, f x y|
          ≤ ∫ y in D, ‖f x y‖ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := f x)
        _ ≤ ∫ y in D, (C_sg * (2 : ℝ) ^ (d - 1)) *
              (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) := by
            refine integral_mono_ae (hy_i x hx).norm hdom ?_
            filter_upwards [ae_restrict_mem hDm, compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D x)]
              with y hy hne
            rw [Real.norm_eq_abs]; simpa [mul_assoc] using hf_bd x hx y hy (Ne.symm hne)
        _ = (C_sg * (2 : ℝ) ^ (d - 1)) * ∫ y in D, ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) :=
            integral_const_mul _ _
        _ ≤ (C_sg * (2 : ℝ) ^ (d - 1)) * (C_int0 * L) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∫ y in D, ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))
                ≤ ∫ y : Ed d, ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) :=
                  setIntegral_le_integral (hh_int.comp_sub_left x)
                    (Eventually.of_forall fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)
              _ = ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2)) :=
                  integral_sub_left_eq_self
                    (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2))) volume x
              _ ≤ C_int0 * L := hh_le
    exact ⟨hy_i, hx_i, hd_i⟩
  have hch_m : Measurable (Function.uncurry fun x y : Ed d => if x ∈ D ∧ y ∈ D then g_ch x y else 0) := by
    have h1 : Measurable (Function.uncurry fun x y : Ed d =>
        shortK ((d : ℝ) - 1) L ‖eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y‖) :=
      hsh_meas.comp (((eaMicroSmooth_contDiff d hd U hR_pos).continuous.comp continuous_fst).sub
        ((eaMicroSmooth_contDiff d hd U hR_pos).continuous.comp continuous_snd)).norm.measurable
    have heq : (Function.uncurry fun x y : Ed d => if x ∈ D ∧ y ∈ D then g_ch x y else 0) =
        fun p => if p ∈ D ×ˢ D then shortK ((d : ℝ) - 1) L ‖eaMicroSmooth d hd U R p.1 - eaMicroSmooth d hd U R p.2‖ else 0 := by
      funext ⟨x, y⟩
      by_cases hp : x ∈ D ∧ y ∈ D
      · simp only [Function.uncurry, hp, mem_prod]
        have hxR : ‖x‖ ≤ R / 4 := by
          have hx' : ‖x - zc‖ ≤ (d : ℝ) * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hp.1
          have htri : ‖x‖ ≤ ‖x - zc‖ + ‖zc‖ := by simpa [sub_add_cancel] using norm_add_le (x - zc) zc
          have hzc : ‖zc‖ ≤ R / 8 := by rw [← hu0_R, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]; nlinarith [hu0_le]
          linarith
        have hyR : ‖y‖ ≤ R / 4 := by
          have hy' : ‖y - zc‖ ≤ (d : ℝ) * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hp.2
          have htri : ‖y‖ ≤ ‖y - zc‖ + ‖zc‖ := by simpa [sub_add_cancel] using norm_add_le (y - zc) zc
          have hzc : ‖zc‖ ≤ R / 8 := by rw [← hu0_R, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]; nlinarith [hu0_le]
          linarith
        dsimp [g_ch]
        rw [eaMicroSmooth_eq_eaMicro d hd U hR_pos hxR, eaMicroSmooth_eq_eaMicro d hd U hR_pos hyR]
      · simp [Function.uncurry, hp]
    rw [heq]; exact h1.ite (hDm.prod hDm) measurable_const
  have hfl_m : Measurable (Function.uncurry fun x y : Ed d => if x ∈ D ∧ y ∈ D then g_fl x y else 0) :=
    (hsh_meas.comp (A.continuous.comp (subCLM (Ed d)).continuous).norm.measurable).ite
      (hDm.prod hDm) measurable_const
  have hch_i := hg_int g_ch (fun x hx y hy hxy => by
    have hxR : ‖x‖ ≤ R / 2 := by
      have hx' : ‖x - zc‖ ≤ (d : ℝ) * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hx
      have htri : ‖x‖ ≤ ‖x - zc‖ + ‖zc‖ := by simpa [sub_add_cancel] using norm_add_le (x - zc) zc
      have hzc : ‖zc‖ ≤ R / 8 := by rw [← hu0_R, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]; nlinarith [hu0_le]
      linarith
    have hyR : ‖y‖ ≤ R / 2 := by
      have hy' : ‖y - zc‖ ≤ (d : ℝ) * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hy
      have htri : ‖y‖ ≤ ‖y - zc‖ + ‖zc‖ := by simpa [sub_add_cancel] using norm_add_le (y - zc) zc
      have hzc : ‖zc‖ ≤ R / 8 := by rw [← hu0_R, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]; nlinarith [hu0_le]
      linarith
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hbil := (eaMicro_bilipschitz d hd U hR_pos hxR hyR).1
    dsimp [g_ch]; rw [abs_of_nonneg (shortK_nonneg hs_pos hL_pos _)]
    refine (hC_sg L hL_pos ‖eaMicro d hd U R x - eaMicro d hd U R y‖ (by linarith)).trans ?_
    have hrp : ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1)) := by
      have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hbil (by linarith)
      rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h
      have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
          show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
      rwa [h2] at h
    have hexp : Real.exp (-(‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ 2) / (2 * L ^ 2)) ≤
        Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hbil 2; ring_nf at h ⊢; linarith
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ 2 * (8 * L ^ 2) =
          (4 * ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ 2) * (2 * L ^ 2) := by ring
      rw [h8]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc C_sg * ‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ (-((d : ℝ) - 1)) *
            Real.exp (-(‖eaMicro d hd U R x - eaMicro d hd U R y‖ ^ 2) / (2 * L ^ 2))
        ≤ C_sg * ((2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrp hC_sg_pos.le) hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by ring) hch_m
  have hfl_i := hg_int g_fl (fun x _ y _ hxy => by
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hbil : (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖A (x - y)‖ := by linarith [(hA_bilip (x - y)).1]
    have hA_pos : 0 < ‖A (x - y)‖ := by linarith
    dsimp [g_fl]; rw [abs_of_nonneg (shortK_nonneg hs_pos hL_pos _)]
    refine (hC_sg L hL_pos ‖A (x - y)‖ hA_pos).trans ?_
    have hrp : ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1)) := by
      have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hbil (by linarith)
      rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h
      have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
          show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
      rwa [h2] at h
    have hexp : Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * L ^ 2)) ≤ Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ ‖A (x - y)‖ ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hbil 2; ring_nf at h ⊢; linarith
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : ‖A (x - y)‖ ^ 2 * (8 * L ^ 2) = (4 * ‖A (x - y)‖ ^ 2) * (2 * L ^ 2) := by ring
      rw [h8]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc C_sg * ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * L ^ 2))
        ≤ C_sg * ((2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrp hC_sg_pos.le) hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by ring) hfl_m
  unfold E_box_short_chord H_box
  rw [← bivSignedOffDiag_sub hch_i.1 hfl_i.1 hch_i.2.1 hfl_i.2.1 hch_i.2.2 hfl_i.2.2 hDm]
  have habs := hC_abs M pts hsep z0 W L (C_pt * (W / R)) hW1 hL1 (by positivity) D hDm Subset.rfl
    (fun x y => g_ch x y - g_fl x y)
    (fun x hx => ((hch_i.1 x hx).sub (hfl_i.1 x hx)).aestronglyMeasurable)
    (fun y hy => ((hch_i.2.1 y hy).sub (hfl_i.2.1 y hy)).aestronglyMeasurable) hpt_bd
  exact habs.trans_eq (by ring)

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy
