import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexCharts
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelResidue
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelBezout

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3 (Base Cubic Data, Joint `divDiff` Smoothness, Cramer Solver & Canonical Charts)

Provides all foundational concrete & analytic ingredients for `Stage3/ComplexAbelAddition.lean`:
1. Joint `ContDiffOn ℂ 1` / `HasStrictFDerivAt` of `divDiff φ : ℂ × ℂ → ℂ` and `ℂ`-linearity.
2. Cramer-rule `9 × 9` linear solver `solveLinear9` with `HasStrictFDerivAt` / `DifferentiableAt`.
3. Cubic discriminant `qfDiscY` (unramifiedness for `qfDiscY y ≠ 0` and for `100 ≤ ‖y‖`).
4. Concrete base cubic `c0 = ![-2, 3, 0, 0, 1, -3, 0, 1, 0, 0]`, residual points `P₅, S₁, S₂`,
   `cubicDetPoly c0 ≠ 0`, and invertibility of `MF0` (`det = -24`) and `MG0` (`det = 88 √37`)
   verified instantaneously via exact integer inverse certificates!
5. Explicit canonical charts `CanonicalCharts` around `(P₀, P₁, P₄)` with exact 1st & 2nd
   derivatives of `w₀, w₁, w₂` and `F₀ ∘ γ_j`, injectivity of `y₀, y₁, y₂`, uniform `-1` sign
   identity `omegaPull_eq_neg_affine`, and local Abel–Jacobi diffeomorphism `(ajLoc, ajInv)`.
-/

open Polynomial Set Filter Topology MeasureTheory
open scoped Classical Interval

namespace BdmtvSplitCartan13.Stage3

/-! ## 1. Joint `HasStrictFDerivAt` and Linearity of `divDiff` -/

lemma divDiff_add {φ ψ : ℂ → ℂ} {r : ℝ}
    (hφ : ContDiffOn ℂ (⊤ : ℕ∞) φ (Metric.ball 0 r))
    (hψ : ContDiffOn ℂ (⊤ : ℕ∞) ψ (Metric.ball 0 r))
    {a b : ℂ} (ha : a ∈ Metric.ball 0 r) (hb : b ∈ Metric.ball 0 r) :
    divDiff (fun t => φ t + ψ t) a b = divDiff φ a b + divDiff ψ a b := by
  have hseg : ∀ s ∈ Set.uIcc (0 : ℝ) 1, a + (s : ℂ) * (b - a) ∈ Metric.ball 0 r := by
    intro s hs
    have hs01 : 0 ≤ s ∧ s ≤ 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
    have hconv := convex_ball (0 : ℂ) r ha hb (show 0 ≤ 1 - s by linarith) hs01.1 (by ring)
    have heq : (1 - s) • a + s • b = a + (s : ℂ) * (b - a) := by
      simp only [Complex.real_smul]; push_cast; ring
    rwa [heq] at hconv
  have hφ' : ContinuousOn (deriv φ) (Metric.ball 0 r) :=
    (((contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ∞)) Metric.isOpen_ball).mp
      (hφ.of_le (by norm_cast))).2.2).continuousOn
  have hψ' : ContinuousOn (deriv ψ) (Metric.ball 0 r) :=
    (((contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ∞)) Metric.isOpen_ball).mp
      (hψ.of_le (by norm_cast))).2.2).continuousOn
  have hi1 : IntervalIntegrable (fun s : ℝ => deriv φ (a + (s : ℂ) * (b - a))) volume 0 1 :=
    (hφ'.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn hseg).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s : ℝ => deriv ψ (a + (s : ℂ) * (b - a))) volume 0 1 :=
    (hψ'.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn hseg).intervalIntegrable
  dsimp only [divDiff]
  rw [← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hz := hseg s hs
  have hd1 := ((hφ.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd2 := ((hψ.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  exact (hd1.add hd2).deriv

lemma divDiff_const_mul {φ : ℂ → ℂ} (c : ℂ) {r : ℝ}
    (hφ : ContDiffOn ℂ (⊤ : ℕ∞) φ (Metric.ball 0 r))
    {a b : ℂ} (ha : a ∈ Metric.ball 0 r) (hb : b ∈ Metric.ball 0 r) :
    divDiff (fun t => c * φ t) a b = c * divDiff φ a b := by
  have hseg : ∀ s ∈ Set.uIcc (0 : ℝ) 1, a + (s : ℂ) * (b - a) ∈ Metric.ball 0 r := by
    intro s hs
    have hs01 : 0 ≤ s ∧ s ≤ 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
    have hconv := convex_ball (0 : ℂ) r ha hb (show 0 ≤ 1 - s by linarith) hs01.1 (by ring)
    have heq : (1 - s) • a + s • b = a + (s : ℂ) * (b - a) := by
      simp only [Complex.real_smul]; push_cast; ring
    rwa [heq] at hconv
  dsimp only [divDiff]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hz := hseg s hs
  have hd := ((hφ.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  exact (hd.const_mul c).deriv

lemma divDiff_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (φ : ι → ℂ → ℂ) {r : ℝ}
    (hφ : ∀ k ∈ s, ContDiffOn ℂ (⊤ : ℕ∞) (φ k) (Metric.ball 0 r))
    {a b : ℂ} (ha : a ∈ Metric.ball 0 r) (hb : b ∈ Metric.ball 0 r) :
    divDiff (fun t => ∑ k ∈ s, c k * φ k t) a b = ∑ k ∈ s, c k * divDiff (φ k) a b := by
  induction s using Finset.induction_on with
  | empty => simp [divDiff]
  | @insert k s hk ih =>
    have hφk : ContDiffOn ℂ (⊤ : ℕ∞) (φ k) (Metric.ball 0 r) := hφ k (Finset.mem_insert_self k s)
    have hφs : ∀ j ∈ s, ContDiffOn ℂ (⊤ : ℕ∞) (φ j) (Metric.ball 0 r) :=
      fun j hj => hφ j (Finset.mem_insert_of_mem hj)
    have hsum_sm : ContDiffOn ℂ (⊤ : ℕ∞) (fun t => ∑ j ∈ s, c j * φ j t) (Metric.ball 0 r) :=
      ContDiffOn.sum fun j hj => contDiffOn_const.mul (hφs j hj)
    have heq : (fun t => ∑ j ∈ insert k s, c j * φ j t) =
        (fun t => c k * φ k t + ∑ j ∈ s, c j * φ j t) := by
      ext t; exact Finset.sum_insert hk
    rw [heq, divDiff_add (contDiffOn_const.mul hφk) hsum_sm ha hb,
      divDiff_const_mul (c k) hφk ha hb, ih hφs, Finset.sum_insert hk]

/-- Explicit joint Fréchet derivative of `p : ℂ × ℂ ↦ divDiff φ p.1 p.2`. -/
noncomputable def divDiffFDeriv (φ : ℂ → ℂ) (p : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  (∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) * deriv (deriv φ) (p.1 + (s : ℂ) * (p.2 - p.1))) •
      ContinuousLinearMap.fst ℂ ℂ ℂ +
  (∫ s in (0 : ℝ)..1, (s : ℂ) * deriv (deriv φ) (p.1 + (s : ℂ) * (p.2 - p.1))) •
      ContinuousLinearMap.snd ℂ ℂ ℂ

lemma divDiff_hasFDerivAt {φ : ℂ → ℂ} {r : ℝ}
    (hφ : ContDiffOn ℂ (⊤ : ℕ∞) φ (Metric.ball 0 r))
    {p : ℂ × ℂ} (hp1 : p.1 ∈ Metric.ball 0 r) (hp2 : p.2 ∈ Metric.ball 0 r) :
    HasFDerivAt (fun q : ℂ × ℂ => divDiff φ q.1 q.2) (divDiffFDeriv φ p) p := by
  have hφ' : ContDiffOn ℂ ((0 : ℕ∞) + 1) (deriv φ) (Metric.ball 0 r) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := ((0 : ℕ∞) + 1 : WithTop ℕ∞)) Metric.isOpen_ball).mp
      (hφ.of_le (by norm_cast))).2.2
  have hφ'' : ContinuousOn (deriv (deriv φ)) (Metric.ball 0 r) :=
    (((contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ∞)) Metric.isOpen_ball).mp hφ').2.2).continuousOn
  let maxN : ℝ := max ‖p.1‖ ‖p.2‖
  have hmax_lt : maxN < r := max_lt (by simpa [Metric.mem_ball, dist_zero_right] using hp1)
    (by simpa [Metric.mem_ball, dist_zero_right] using hp2)
  let ε : ℝ := (r - maxN) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hclosed_sub : Metric.closedBall (0 : ℂ) (maxN + ε) ⊆ Metric.ball 0 r := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right]
    have : ‖z‖ ≤ maxN + ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    dsimp [ε] at this; linarith
  have hseg : ∀ q : ℂ × ℂ, q ∈ Metric.ball p ε → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      q.1 + (s : ℂ) * (q.2 - q.1) ∈ Metric.closedBall (0 : ℂ) (maxN + ε) := by
    intro q hq s hs
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
    have h1 : ‖q.1‖ ≤ maxN + ε := by
      have ha' := norm_add_le (q.1 - p.1) p.1; rw [sub_add_cancel] at ha'
      have hd : ‖q.1 - p.1‖ < ε := by simpa [dist_eq_norm] using hq.1
      linarith [le_max_left ‖p.1‖ ‖p.2‖]
    have h2 : ‖q.2‖ ≤ maxN + ε := by
      have hb' := norm_add_le (q.2 - p.2) p.2; rw [sub_add_cancel] at hb'
      have hd : ‖q.2 - p.2‖ < ε := by simpa [dist_eq_norm] using hq.2
      linarith [le_max_right ‖p.1‖ ‖p.2‖]
    have hrew : q.1 + (s : ℂ) * (q.2 - q.1) = ((1 - s : ℝ) : ℂ) * q.1 + (s : ℂ) * q.2 := by push_cast; ring
    rw [Metric.mem_closedBall, dist_zero_right, hrew]
    have ht := norm_add_le (((1 - s : ℝ) : ℂ) * q.1) ((s : ℂ) * q.2)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1] at ht
    nlinarith [hs.1, hs.2]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (maxN + ε)).exists_bound_of_continuousOn
    (hφ''.mono hclosed_sub)
  let F' : (ℂ × ℂ) → ℝ → ((ℂ × ℂ) →L[ℂ] ℂ) := fun q s =>
    (((1 - s : ℝ) : ℂ) * deriv (deriv φ) (q.1 + (s : ℂ) * (q.2 - q.1))) •
      ContinuousLinearMap.fst ℂ ℂ ℂ +
    ((s : ℂ) * deriv (deriv φ) (q.1 + (s : ℂ) * (q.2 - q.1))) •
      ContinuousLinearMap.snd ℂ ℂ ℂ
  have hmain := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume)
    (F := fun (q : ℂ × ℂ) (s : ℝ) => deriv φ (q.1 + (s : ℂ) * (q.2 - q.1)))
    (F' := F')
    (bound := fun _ => 2 * max M 0)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (x₀ := p) (s := Metric.ball p ε)
    (Metric.ball_mem_nhds p hε)
    (by
      filter_upwards [Metric.ball_mem_nhds p hε] with q hq
      have hc : ContinuousOn (fun s : ℝ => deriv φ (q.1 + (s : ℂ) * (q.2 - q.1))) (Set.uIcc 0 1) :=
        hφ'.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun s hs => hclosed_sub (hseg q hq s (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs))
      exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (by
      have hc : ContinuousOn (fun s : ℝ => deriv φ (p.1 + (s : ℂ) * (p.2 - p.1))) (Set.uIcc 0 1) :=
        hφ'.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun s hs => hclosed_sub (hseg p (Metric.mem_ball_self hε) s
            (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs))
      exact hc.intervalIntegrable)
    (by
      have hc2 : ContinuousOn (fun s : ℝ => deriv (deriv φ) (p.1 + (s : ℂ) * (p.2 - p.1))) (Set.uIcc 0 1) :=
        hφ''.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun s hs => hclosed_sub (hseg p (Metric.mem_ball_self hε) s
            (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs))
      have hcF' : ContinuousOn (F' p) (Set.uIcc 0 1) := by
        dsimp only [F']
        refine ContinuousOn.add ?_ ?_
        · exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.mul hc2).smul
            continuousOn_const
        · exact (Complex.continuous_ofReal.continuousOn.mul hc2).smul continuousOn_const
      exact (hcF'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (by
      filter_upwards with s hs q hq
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
        Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs)
      have hbd := le_trans (hM _ (hseg q hq s hs01)) (le_max_left M 0)
      have hfst : ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simp [Prod.norm_def]
      have hsnd : ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simp [Prod.norm_def]
      dsimp only [F']
      have ht := norm_add_le
        ((((1 - s : ℝ) : ℂ) * deriv (deriv φ) (q.1 + (s : ℂ) * (q.2 - q.1))) • ContinuousLinearMap.fst ℂ ℂ ℂ)
        (((s : ℂ) * deriv (deriv φ) (q.1 + (s : ℂ) * (q.2 - q.1))) • ContinuousLinearMap.snd ℂ ℂ ℂ)
      rw [norm_smul, norm_smul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs01.2]),
        abs_of_nonneg hs01.1] at ht
      have h1 : (1 - s) * ‖deriv (deriv φ) (q.1 + (s : ℂ) * (q.2 - q.1))‖ * ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ max M 0 := by
        calc _ ≤ 1 * max M 0 * 1 := mul_le_mul (mul_le_mul (by linarith [hs01.1]) hbd (norm_nonneg _) zero_le_one)
              hfst (norm_nonneg _) (by positivity)
          _ = max M 0 := by ring
      have h2 : s * ‖deriv (deriv φ) (q.1 + (s : ℂ) * (q.2 - q.1))‖ * ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ max M 0 := by
        calc _ ≤ 1 * max M 0 * 1 := mul_le_mul (mul_le_mul hs01.2 hbd (norm_nonneg _) zero_le_one)
              hsnd (norm_nonneg _) (by positivity)
          _ = max M 0 := by ring
      linarith)
    intervalIntegrable_const
    (by
      filter_upwards with s hs q hq
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
        Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs)
      have hd_at : HasDerivAt (deriv φ) (deriv (deriv φ) (q.1 + (s : ℂ) * (q.2 - q.1)))
          (q.1 + (s : ℂ) * (q.2 - q.1)) :=
        ((hφ'.differentiableOn (by simp)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (hclosed_sub (hseg q hq s hs01)))).hasDerivAt
      have hlin : HasFDerivAt (fun x : ℂ × ℂ => x.1 + (s : ℂ) * (x.2 - x.1))
          (((1 - s : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
            (s : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) q := by
        have h1 := hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := q)
        have h2 := hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := q)
        convert h1.add ((h2.sub h1).const_smul (s : ℂ)) using 1
        ext <;> simp [sub_eq_add_neg]
      have hcomp := hd_at.hasFDerivAt.comp q hlin
      have hEq : F' q s = (ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv φ) (q.1 + (s : ℂ) * (q.2 - q.1)))).comp
          (((1 - s : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
            (s : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) := by
        ext <;> simp [F']
      rw [hEq]; exact hcomp)
  have hF'_int : ∫ s in (0 : ℝ)..1, F' p s = divDiffFDeriv φ p := by
    have hc2 : ContinuousOn (fun s : ℝ => deriv (deriv φ) (p.1 + (s : ℂ) * (p.2 - p.1))) (Set.uIcc 0 1) :=
      hφ''.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun s hs => hclosed_sub (hseg p (Metric.mem_ball_self hε) s
          (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs))
    have hi1 : IntervalIntegrable (fun s : ℝ =>
        (((1 - s : ℝ) : ℂ) * deriv (deriv φ) (p.1 + (s : ℂ) * (p.2 - p.1))) •
          ContinuousLinearMap.fst ℂ ℂ ℂ) volume 0 1 :=
      (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.mul hc2).smul
        continuousOn_const).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s : ℝ =>
        ((s : ℂ) * deriv (deriv φ) (p.1 + (s : ℂ) * (p.2 - p.1))) •
          ContinuousLinearMap.snd ℂ ℂ ℂ) volume 0 1 :=
      ((Complex.continuous_ofReal.continuousOn.mul hc2).smul continuousOn_const).intervalIntegrable
    dsimp only [F', divDiffFDeriv]
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  rw [hF'_int] at hmain
  exact hmain

lemma divDiff_hasStrictFDerivAt {φ : ℂ → ℂ} {r : ℝ}
    (hφ : ContDiffOn ℂ (⊤ : ℕ∞) φ (Metric.ball 0 r))
    {p : ℂ × ℂ} (hp1 : p.1 ∈ Metric.ball 0 r) (hp2 : p.2 ∈ Metric.ball 0 r) :
    HasStrictFDerivAt (fun q : ℂ × ℂ => divDiff φ q.1 q.2) (divDiffFDeriv φ p) p := by
  have hφ' : ContDiffOn ℂ ((0 : ℕ∞) + 1) (deriv φ) (Metric.ball 0 r) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := ((0 : ℕ∞) + 1 : WithTop ℕ∞)) Metric.isOpen_ball).mp
      (hφ.of_le (by norm_cast))).2.2
  have hφ'' : ContinuousOn (deriv (deriv φ)) (Metric.ball 0 r) :=
    (((contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ∞)) Metric.isOpen_ball).mp hφ').2.2).continuousOn
  have hopen : IsOpen (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hfd_cont : ContinuousOn (divDiffFDeriv φ) (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) := by
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    let maxN : ℝ := max ‖q.1‖ ‖q.2‖
    have hmax_lt : maxN < r := max_lt (by simpa [Metric.mem_ball, dist_zero_right] using hq.1)
      (by simpa [Metric.mem_ball, dist_zero_right] using hq.2)
    let ε : ℝ := (r - maxN) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hclosed_sub : Metric.closedBall (0 : ℂ) (maxN + ε) ⊆ Metric.ball 0 r := fun z hz => by
      rw [Metric.mem_ball, dist_zero_right]
      have : ‖z‖ ≤ maxN + ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      dsimp [ε] at this; linarith
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (maxN + ε)).exists_bound_of_continuousOn
      (hφ''.mono hclosed_sub)
    have hseg : ∀ x : ℂ × ℂ, x ∈ Metric.ball q ε → ∀ s ∈ Set.Icc (0 : ℝ) 1,
        x.1 + (s : ℂ) * (x.2 - x.1) ∈ Metric.closedBall (0 : ℂ) (maxN + ε) := by
      intro x hx s hs
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hx
      have h1 : ‖x.1‖ ≤ maxN + ε := by
        have ha' := norm_add_le (x.1 - q.1) q.1; rw [sub_add_cancel] at ha'
        have hd : ‖x.1 - q.1‖ < ε := by simpa [dist_eq_norm] using hx.1
        linarith [le_max_left ‖q.1‖ ‖q.2‖]
      have h2 : ‖x.2‖ ≤ maxN + ε := by
        have hb' := norm_add_le (x.2 - q.2) q.2; rw [sub_add_cancel] at hb'
        have hd : ‖x.2 - q.2‖ < ε := by simpa [dist_eq_norm] using hx.2
        linarith [le_max_right ‖q.1‖ ‖q.2‖]
      have hrew : x.1 + (s : ℂ) * (x.2 - x.1) = ((1 - s : ℝ) : ℂ) * x.1 + (s : ℂ) * x.2 := by push_cast; ring
      rw [Metric.mem_closedBall, dist_zero_right, hrew]
      have ht := norm_add_le (((1 - s : ℝ) : ℂ) * x.1) ((s : ℂ) * x.2)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1] at ht
      nlinarith [hs.1, hs.2]
    have hc_int : ∀ (w : ℝ → ℂ), Continuous w → (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖w s‖ ≤ 1) →
        ContinuousAt (fun x : ℂ × ℂ => ∫ s in (0 : ℝ)..1, w s * deriv (deriv φ) (x.1 + (s : ℂ) * (x.2 - x.1))) q := by
      intro w hw hw1
      exact intervalIntegral.continuousAt_of_dominated_interval
        (F := fun (x : ℂ × ℂ) (s : ℝ) => w s * deriv (deriv φ) (x.1 + (s : ℂ) * (x.2 - x.1)))
        (bound := fun _ => max M 0)
        (by
          filter_upwards [Metric.ball_mem_nhds q hε] with x hx
          have hc : ContinuousOn (fun s : ℝ => w s * deriv (deriv φ) (x.1 + (s : ℂ) * (x.2 - x.1))) (Set.uIcc 0 1) :=
            hw.continuousOn.mul (hφ''.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
              fun s hs => hclosed_sub (hseg x hx s (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs)))
          exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
        (by
          filter_upwards [Metric.ball_mem_nhds q hε] with x hx
          filter_upwards with s hs
          have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
            Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs)
          rw [norm_mul]
          calc ‖w s‖ * ‖deriv (deriv φ) (x.1 + (s : ℂ) * (x.2 - x.1))‖
              ≤ 1 * max M 0 := mul_le_mul (hw1 s hs01) (le_trans (hM _ (hseg x hx s hs01)) (le_max_left M 0))
                (norm_nonneg _) zero_le_one
            _ = max M 0 := one_mul _)
        intervalIntegrable_const
        (by
          filter_upwards with s hs
          have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
            Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs)
          have hc_arg : ContinuousAt (fun x : ℂ × ℂ => x.1 + (s : ℂ) * (x.2 - x.1)) q := by fun_prop
          have hmem : q.1 + (s : ℂ) * (q.2 - q.1) ∈ Metric.ball 0 r :=
            hclosed_sub (hseg q (Metric.mem_ball_self hε) s hs01)
          exact continuousAt_const.mul (ContinuousAt.comp (g := deriv (deriv φ))
            (f := fun x : ℂ × ℂ => x.1 + (s : ℂ) * (x.2 - x.1))
            (hφ''.continuousAt (Metric.isOpen_ball.mem_nhds hmem)) hc_arg))
    have hc1 := hc_int (fun s : ℝ => ((1 - s : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)) fun s hs => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
    have hc2 := hc_int (fun s : ℝ => (s : ℂ)) Complex.continuous_ofReal fun s hs => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2
    exact (hc1.smul continuousAt_const).add (hc2.smul continuousAt_const)
  have hcd : ContDiffOn ℂ ((0 : ℕ∞) + 1) (fun q : ℂ × ℂ => divDiff φ q.1 q.2)
      (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hopen]
    refine ⟨fun q hq => (divDiff_hasFDerivAt hφ hq.1 hq.2).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    have h0 : ((0 : ℕ∞) : WithTop ℕ∞) = 0 := rfl
    rw [h0, contDiffOn_zero]
    exact hfd_cont.congr fun q hq => (divDiff_hasFDerivAt hφ hq.1 hq.2).fderiv
  exact (hcd.contDiffAt (hopen.mem_nhds ⟨hp1, hp2⟩)).hasStrictFDerivAt (divDiff_hasFDerivAt hφ hp1 hp2) (by simp)

/-! ## 2. Cramer-Rule `9 × 9` Linear Solver with Smoothness -/

/-- Cramer-rule `9 × 9` linear system solver `M⁻¹ * v = (det M)⁻¹ • adj(M) * v`. -/
noncomputable def solveLinear9 (M : Matrix (Fin 9) (Fin 9) ℂ) (v : Fin 9 → ℂ) : Fin 9 → ℂ :=
  (M.det)⁻¹ • M.adjugate.mulVec v

lemma solveLinear9_mulVec {M : Matrix (Fin 9) (Fin 9) ℂ} (hdet : M.det ≠ 0) (v : Fin 9 → ℂ) :
    M.mulVec (solveLinear9 M v) = v := by
  dsimp only [solveLinear9]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]

lemma solveLinear9_unique {M : Matrix (Fin 9) (Fin 9) ℂ} (hdet : M.det ≠ 0) {v x : Fin 9 → ℂ}
    (hx : M.mulVec x = v) : x = solveLinear9 M v := by
  dsimp only [solveLinear9]
  rw [← hx, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul, inv_mul_cancel₀ hdet, one_smul]

lemma matrix_det_hasStrictFDerivAt {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E → Matrix (Fin n) (Fin n) ℂ) (p₀ : E)
    (hM : ∀ i j, ∃ L : E →L[ℂ] ℂ, HasStrictFDerivAt (fun p => M p i j) L p₀) :
    ∃ L : E →L[ℂ] ℂ, HasStrictFDerivAt (fun p => (M p).det) L p₀ := by
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      ∃ L : E →L[ℂ] ℂ, HasStrictFDerivAt (fun p => (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M p (σ i) i) L p₀ := by
    intro σ
    suffices h : ∀ s : Finset (Fin n),
        ∃ L : E →L[ℂ] ℂ, HasStrictFDerivAt (fun p => ∏ i ∈ s, M p (σ i) i) L p₀ by
      obtain ⟨L, hL⟩ := h Finset.univ
      exact ⟨(Equiv.Perm.sign σ : ℂ) • L, hL.const_mul _⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simpa using hasStrictFDerivAt_const (1 : ℂ) p₀⟩
    | @insert a s ha ih =>
      obtain ⟨La, hLa⟩ := hM (σ a) a
      obtain ⟨Ls, hLs⟩ := ih
      have hm := hLa.mul hLs
      exact ⟨_, hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => (Finset.prod_insert ha).symm)⟩
  choose Lσ hLσ using hprod
  refine ⟨∑ σ : Equiv.Perm (Fin n), Lσ σ, ?_⟩
  have hsum := HasStrictFDerivAt.sum (u := Finset.univ)
    (A := fun σ p => (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M p (σ i) i)
    (A' := Lσ) fun σ _ => hLσ σ
  convert hsum using 1
  ext p
  simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]

lemma matrix_det_differentiableAt {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E → Matrix (Fin n) (Fin n) ℂ) (p : E)
    (hM : ∀ i j, DifferentiableAt ℂ (fun q => M q i j) p) :
    DifferentiableAt ℂ (fun q => (M q).det) p := by
  have hrew : (fun q => (M q).det) =
      fun q => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M q (σ i) i := by
    ext q; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  refine DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).mul ?_
  suffices h : ∀ s : Finset (Fin n), DifferentiableAt ℂ (fun q => ∏ i ∈ s, M q (σ i) i) p from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hm := (hM (σ a) a).mul ih
    exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => Finset.prod_insert ha)

lemma solveLinear9_hasStrictFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E → Matrix (Fin 9) (Fin 9) ℂ) (v : E → (Fin 9 → ℂ)) (p₀ : E)
    (hM : ∀ i j, ∃ L : E →L[ℂ] ℂ, HasStrictFDerivAt (fun p => M p i j) L p₀)
    (hv : ∀ i, ∃ L : E →L[ℂ] ℂ, HasStrictFDerivAt (fun p => v p i) L p₀)
    (hdet : (M p₀).det ≠ 0) :
    ∃ L : E →L[ℂ] (Fin 9 → ℂ), HasStrictFDerivAt (fun p => solveLinear9 (M p) (v p)) L p₀ := by
  obtain ⟨Ld, hLd⟩ := matrix_det_hasStrictFDerivAt M p₀ hM
  have hadj : ∀ i j : Fin 9, ∃ L : E →L[ℂ] ℂ, HasStrictFDerivAt (fun p => (M p).adjugate i j) L p₀ := by
    intro i j
    have hsub : ∀ a b : Fin 9, ∃ L : E →L[ℂ] ℂ,
        HasStrictFDerivAt (fun p => (M p).updateRow j (Pi.single i 1) a b) L p₀ := by
      intro a b
      by_cases haj : a = j
      · subst haj
        refine ⟨0, ?_⟩
        simpa [Matrix.updateRow_self] using hasStrictFDerivAt_const (Pi.single (M := fun _ => ℂ) i (1 : ℂ) b) p₀
      · obtain ⟨L, hL⟩ := hM a b
        exact ⟨L, by simpa [Matrix.updateRow_ne haj] using hL⟩
    obtain ⟨L, hL⟩ := matrix_det_hasStrictFDerivAt (fun p => (M p).updateRow j (Pi.single i 1)) p₀ hsub
    exact ⟨L, by simpa only [Matrix.adjugate_apply] using hL⟩
  have hcoord : ∀ i : Fin 9, ∃ L : E →L[ℂ] ℂ, HasStrictFDerivAt (fun p => solveLinear9 (M p) (v p) i) L p₀ := by
    intro i
    have hterm : ∀ j : Fin 9, ∃ L : E →L[ℂ] ℂ, HasStrictFDerivAt (fun p => (M p).adjugate i j * v p j) L p₀ := by
      intro j
      obtain ⟨La, hLa⟩ := hadj i j
      obtain ⟨Lv, hLv⟩ := hv j
      exact ⟨_, hLa.mul hLv⟩
    choose Lt hLt using hterm
    have hsum := HasStrictFDerivAt.sum (u := Finset.univ)
      (A := fun j p => (M p).adjugate i j * v p j) (A' := Lt) fun j _ => hLt j
    have hinv := (hasStrictDerivAt_inv hdet).hasStrictFDerivAt.comp p₀ hLd
    have hmul := hinv.mul hsum
    exact ⟨_, hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by
      simp [solveLinear9, Matrix.mulVec, dotProduct])⟩
  choose Lc hLc using hcoord
  exact ⟨ContinuousLinearMap.pi Lc, hasStrictFDerivAt_pi.mpr hLc⟩

lemma solveLinear9_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E → Matrix (Fin 9) (Fin 9) ℂ) (v : E → (Fin 9 → ℂ)) (p : E)
    (hM : ∀ i j, DifferentiableAt ℂ (fun q => M q i j) p)
    (hv : ∀ i, DifferentiableAt ℂ (fun q => v q i) p)
    (hdet : (M p).det ≠ 0) :
    DifferentiableAt ℂ (fun q => solveLinear9 (M q) (v q)) p := by
  have hd : DifferentiableAt ℂ (fun q => (M q).det) p := matrix_det_differentiableAt M p hM
  have hadj : ∀ i j : Fin 9, DifferentiableAt ℂ (fun q => (M q).adjugate i j) p := by
    intro i j
    have hsub : ∀ a b : Fin 9, DifferentiableAt ℂ (fun q => (M q).updateRow j (Pi.single i 1) a b) p := by
      intro a b
      by_cases haj : a = j
      · subst haj
        simp [Matrix.updateRow_self]
      · simpa [Matrix.updateRow_ne haj] using hM a b
    simpa only [Matrix.adjugate_apply] using matrix_det_differentiableAt (fun q => (M q).updateRow j (Pi.single i 1)) p hsub
  rw [differentiableAt_pi]
  intro i
  have hrew : (fun q => solveLinear9 (M q) (v q) i) =
      fun q => ((M q).det)⁻¹ * ∑ j : Fin 9, (M q).adjugate i j * v q j := by
    ext q; simp [solveLinear9, Matrix.mulVec, dotProduct]
  rw [hrew]
  exact (hd.inv hdet).mul (DifferentiableAt.fun_sum fun j _ => (hadj i j).mul (hv j))

/-! ## 3. Cubic Monomials, Discriminant `qfDiscY`, Base Cubic `c0` and Inverse Certificates -/

/-- The 10 degree-3 monomials in `(x, y, z)` matching the indexing of `evalV3`. -/
def mon3 (k : Fin 10) (x y z : ℂ) : ℂ :=
  match k with
  | 0 => z ^ 3
  | 1 => y * z ^ 2
  | 2 => y ^ 2 * z
  | 3 => y ^ 3
  | 4 => x * z ^ 2
  | 5 => x * y * z
  | 6 => x * y ^ 2
  | 7 => x ^ 2 * z
  | 8 => x ^ 2 * y
  | 9 => x ^ 3

lemma evalV3_eq_sum_mon3 (c : Fin 10 → ℂ) (x y z : ℂ) :
    evalV3 c x y z = ∑ k : Fin 10, c k * mon3 k x y z := by
  simp [evalV3, mon3, Fin.sum_univ_succ]
  ring

/-- The base cubic `F₀ = Z (X - Z) (X - 3 Y + 2 Z)` vanishing doubly at `P₀, P₁, P₄` and
simply at `P₂, P₃, P₆, P₅, S₁, S₂`. -/
def c0 : Fin 10 → ℂ := ![-2, 3, 0, 0, 1, -3, 0, 1, 0, 0]

lemma evalV3_c0_factor (x y z : ℂ) :
    evalV3 c0 x y z = z * (x - z) * (x - 3 * y + 2 * z) := by
  simp [evalV3, c0]; ring

/-- Cubic discriminant in `X` of `Q_f(X, y, 1) = X³ + (-y² - 3) X² + (y³ + 2y + 1) X + (y² - 3y + 1)`. -/
def qfDiscY (y : ℂ) : ℂ :=
  let a₂ := -y ^ 2 - 3
  let a₁ := y ^ 3 + 2 * y + 1
  let a₀ := y ^ 2 - 3 * y + 1
  a₂ ^ 2 * a₁ ^ 2 - 4 * a₁ ^ 3 - 4 * a₂ ^ 3 * a₀ - 27 * a₀ ^ 2 + 18 * a₂ * a₁ * a₀

lemma qfDiscY_continuous : Continuous qfDiscY := by
  unfold qfDiscY; fun_prop

lemma qfDx_ne_zero_of_qfDiscY_ne_zero {y : ℂ} (hd : qfDiscY y ≠ 0) :
    ∀ x : ℂ, qfPoly x y 1 = 0 → qfDx x y 1 ≠ 0 := by
  obtain ⟨r₀, r₁, r₂, hfac, ha2, ha1, ha0⟩ := qfAtY_exists_roots y
  have hdisc_eq : qfDiscY y = ((r₀ - r₁) * (r₀ - r₂) * (r₁ - r₂)) ^ 2 := by
    dsimp only [qfDiscY]
    rw [← ha2, ← ha1, ← ha0]
    ring
  have h01 : r₀ ≠ r₁ := fun h => hd (by rw [hdisc_eq, h]; ring)
  have h02 : r₀ ≠ r₂ := fun h => hd (by rw [hdisc_eq, h]; ring)
  have h12 : r₁ ≠ r₂ := fun h => hd (by rw [hdisc_eq, h]; ring)
  intro x hQx
  have h0 : (qfAtY y).eval x = 0 := by rw [qfAtY_eval]; exact hQx
  rw [hfac] at h0
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
  rw [← qfAtY_deriv_eval, hfac]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rcases mul_eq_zero.mp h0 with h01' | h2'
  · rcases mul_eq_zero.mp h01' with h0' | h1'
    · rw [sub_eq_zero.mp h0']; simp [sub_eq_zero, h01, h02]
    · rw [sub_eq_zero.mp h1']; simp [sub_eq_zero, h01.symm, h12]
  · rw [sub_eq_zero.mp h2']; simp [sub_eq_zero, h02.symm, h12.symm]

set_option maxHeartbeats 600000 in
/-- Any `y` with `‖y‖ ≥ 100` is automatically unramified for `Q_f(X, y, 1)`. -/
lemma qfDx_ne_zero_of_large_y {y : ℂ} (hy : 100 ≤ ‖y‖) :
    ∀ x : ℂ, qfPoly x y 1 = 0 → qfDx x y 1 ≠ 0 := by
  have hpoly : qfDiscY y = y ^ 10 - 4 * y ^ 9 + 14 * y ^ 8 - 52 * y ^ 7 + 119 * y ^ 6 -
      248 * y ^ 5 + 382 * y ^ 4 - 308 * y ^ 3 + 165 * y ^ 2 - 96 * y + 32 := by
    unfold qfDiscY; ring
  refine qfDx_ne_zero_of_qfDiscY_ne_zero fun h0 => ?_
  rw [hpoly] at h0
  have hy_pos : 0 < ‖y‖ := by linarith
  have h1 : ‖y‖ ^ 10 = ‖4 * y ^ 9 - 14 * y ^ 8 + 52 * y ^ 7 - 119 * y ^ 6 + 248 * y ^ 5 -
      382 * y ^ 4 + 308 * y ^ 3 - 165 * y ^ 2 + 96 * y - 32‖ := by
    rw [← norm_pow]
    congr 1; linear_combination h0
  have hle : ‖4 * y ^ 9 - 14 * y ^ 8 + 52 * y ^ 7 - 119 * y ^ 6 + 248 * y ^ 5 -
      382 * y ^ 4 + 308 * y ^ 3 - 165 * y ^ 2 + 96 * y - 32‖ ≤
      4 * ‖y‖ ^ 9 + 14 * ‖y‖ ^ 8 + 52 * ‖y‖ ^ 7 + 119 * ‖y‖ ^ 6 + 248 * ‖y‖ ^ 5 +
      382 * ‖y‖ ^ 4 + 308 * ‖y‖ ^ 3 + 165 * ‖y‖ ^ 2 + 96 * ‖y‖ + 32 := by
    have t1 := norm_sub_le (4 * y ^ 9 - 14 * y ^ 8 + 52 * y ^ 7 - 119 * y ^ 6 + 248 * y ^ 5 -
      382 * y ^ 4 + 308 * y ^ 3 - 165 * y ^ 2 + 96 * y) 32
    have t2 := norm_add_le (4 * y ^ 9 - 14 * y ^ 8 + 52 * y ^ 7 - 119 * y ^ 6 + 248 * y ^ 5 -
      382 * y ^ 4 + 308 * y ^ 3 - 165 * y ^ 2) (96 * y)
    have t3 := norm_sub_le (4 * y ^ 9 - 14 * y ^ 8 + 52 * y ^ 7 - 119 * y ^ 6 + 248 * y ^ 5 -
      382 * y ^ 4 + 308 * y ^ 3) (165 * y ^ 2)
    have t4 := norm_add_le (4 * y ^ 9 - 14 * y ^ 8 + 52 * y ^ 7 - 119 * y ^ 6 + 248 * y ^ 5 -
      382 * y ^ 4) (308 * y ^ 3)
    have t5 := norm_sub_le (4 * y ^ 9 - 14 * y ^ 8 + 52 * y ^ 7 - 119 * y ^ 6 + 248 * y ^ 5) (382 * y ^ 4)
    have t6 := norm_add_le (4 * y ^ 9 - 14 * y ^ 8 + 52 * y ^ 7 - 119 * y ^ 6) (248 * y ^ 5)
    have t7 := norm_sub_le (4 * y ^ 9 - 14 * y ^ 8 + 52 * y ^ 7) (119 * y ^ 6)
    have t8 := norm_add_le (4 * y ^ 9 - 14 * y ^ 8) (52 * y ^ 7)
    have t9 := norm_sub_le (4 * y ^ 9) (14 * y ^ 8)
    simp only [norm_mul, norm_pow, Complex.norm_ofNat] at t1 t2 t3 t4 t5 t6 t7 t8 t9
    linarith
  have hsharp : 4 * ‖y‖ ^ 9 + 14 * ‖y‖ ^ 8 + 52 * ‖y‖ ^ 7 + 119 * ‖y‖ ^ 6 + 248 * ‖y‖ ^ 5 +
      382 * ‖y‖ ^ 4 + 308 * ‖y‖ ^ 3 + 165 * ‖y‖ ^ 2 + 96 * ‖y‖ + 32 ≤ 20 * ‖y‖ ^ 9 := by
    have h8 : 100 * ‖y‖ ^ 8 ≤ ‖y‖ ^ 9 := by rw [pow_succ]; nlinarith [pow_nonneg hy_pos.le 8]
    have h7 : 100 * ‖y‖ ^ 7 ≤ ‖y‖ ^ 8 := by rw [pow_succ]; nlinarith [pow_nonneg hy_pos.le 7]
    have h6 : 100 * ‖y‖ ^ 6 ≤ ‖y‖ ^ 7 := by rw [pow_succ]; nlinarith [pow_nonneg hy_pos.le 6]
    have h5 : 100 * ‖y‖ ^ 5 ≤ ‖y‖ ^ 6 := by rw [pow_succ]; nlinarith [pow_nonneg hy_pos.le 5]
    have h4 : 100 * ‖y‖ ^ 4 ≤ ‖y‖ ^ 5 := by rw [pow_succ]; nlinarith [pow_nonneg hy_pos.le 4]
    have h3 : 100 * ‖y‖ ^ 3 ≤ ‖y‖ ^ 4 := by rw [pow_succ]; nlinarith [pow_nonneg hy_pos.le 3]
    have h2 : 100 * ‖y‖ ^ 2 ≤ ‖y‖ ^ 3 := by rw [pow_succ]; nlinarith [pow_nonneg hy_pos.le 2]
    have h1' : 100 * ‖y‖ ≤ ‖y‖ ^ 2 := by rw [pow_two]; nlinarith
    have h0' : (100 : ℝ) ≤ ‖y‖ := hy
    linarith
  have h10' : 100 * ‖y‖ ^ 9 ≤ ‖y‖ ^ 10 := by rw [pow_succ]; nlinarith [pow_nonneg hy_pos.le 9]
  have hy9 : 0 < ‖y‖ ^ 9 := by positivity
  linarith

/-- Real square root of `37` cast into `ℂ`. -/
noncomputable def sqrt37C : ℂ := ((Real.sqrt 37 : ℝ) : ℂ)

lemma sqrt37C_sq : sqrt37C ^ 2 = 37 := by
  dsimp only [sqrt37C]
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37)]
  norm_num

lemma sqrt37C_re_bounds : (6 : ℝ) < Real.sqrt 37 ∧ Real.sqrt 37 < 6.085 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

lemma sqrt37C_add_ne_zero {a b : ℚ} (h : (a : ℝ) + (b : ℝ) * Real.sqrt 37 ≠ 0) :
    (a : ℂ) + (b : ℂ) * sqrt37C ≠ 0 := by
  intro hc
  apply h
  have hre := congrArg Complex.re hc
  simpa [sqrt37C] using hre

/-- The 3 residual points `S_0 = P_5, S_1, S_2` of `F₀` on `Q_f(ℂ)`. -/
noncomputable def S0Pt : Fin 3 → ℂ × ℂ
  | 0 => (1, -1)
  | 1 => ((7 + sqrt37C) / 2, (11 + sqrt37C) / 6)
  | 2 => ((7 - sqrt37C) / 2, (11 - sqrt37C) / 6)

lemma S0Pt_on_Qf (s : Fin 3) : qfPoly (S0Pt s).1 (S0Pt s).2 1 = 0 := by
  have hs := sqrt37C_sq
  fin_cases s <;> dsimp [S0Pt, qfPoly]
  · ring
  · linear_combination (-(sqrt37C + 2) * (sqrt37C + 5) / 216) * hs
  · linear_combination (-(-sqrt37C + 2) * (-sqrt37C + 5) / 216) * hs

lemma S0Pt_evalV3_c0 (s : Fin 3) : evalV3 c0 (S0Pt s).1 (S0Pt s).2 1 = 0 := by
  fin_cases s <;> dsimp [S0Pt] <;> rw [evalV3_c0_factor] <;> ring

lemma S0Pt_qfDx_ne_zero (s : Fin 3) : qfDx (S0Pt s).1 (S0Pt s).2 1 ≠ 0 := by
  have hs := sqrt37C_sq
  have hbd := sqrt37C_re_bounds
  fin_cases s <;> dsimp [S0Pt, qfDx]
  · norm_num
  · have h : 3 * ((7 + sqrt37C) / 2) ^ 2 * 1 - 2 * ((7 + sqrt37C) / 2) * ((11 + sqrt37C) / 6) ^ 2 -
        6 * ((7 + sqrt37C) / 2) * 1 ^ 2 + ((11 + sqrt37C) / 6) ^ 3 + 2 * ((11 + sqrt37C) / 6) * 1 ^ 2 + 1 ^ 3 =
        ((359 / 54 : ℚ) : ℂ) + ((55 / 54 : ℚ) : ℂ) * sqrt37C := by
      push_cast; linear_combination (-(5 * sqrt37C - 21) / 216) * hs
    rw [h]
    exact sqrt37C_add_ne_zero (a := 359 / 54) (b := 55 / 54) (by push_cast; linarith)
  · have h : 3 * ((7 - sqrt37C) / 2) ^ 2 * 1 - 2 * ((7 - sqrt37C) / 2) * ((11 - sqrt37C) / 6) ^ 2 -
        6 * ((7 - sqrt37C) / 2) * 1 ^ 2 + ((11 - sqrt37C) / 6) ^ 3 + 2 * ((11 - sqrt37C) / 6) * 1 ^ 2 + 1 ^ 3 =
        ((359 / 54 : ℚ) : ℂ) + ((-55 / 54 : ℚ) : ℂ) * sqrt37C := by
      push_cast; linear_combination (-(-5 * sqrt37C - 21) / 216) * hs
    rw [h]
    exact sqrt37C_add_ne_zero (a := 359 / 54) (b := -55 / 54) (by push_cast; linarith)

lemma S0Pt_dF0_dy_ne_zero (s : Fin 3) :
    evalV3Dy c0 (S0Pt s).1 (S0Pt s).2 1 -
      evalV3Dx c0 (S0Pt s).1 (S0Pt s).2 1 * (qfDy (S0Pt s).1 (S0Pt s).2 1 / qfDx (S0Pt s).1 (S0Pt s).2 1) ≠ 0 := by
  have hdx := S0Pt_qfDx_ne_zero s
  intro h0
  have hnum : evalV3Dy c0 (S0Pt s).1 (S0Pt s).2 1 * qfDx (S0Pt s).1 (S0Pt s).2 1 -
      evalV3Dx c0 (S0Pt s).1 (S0Pt s).2 1 * qfDy (S0Pt s).1 (S0Pt s).2 1 = 0 := by
    field_simp [hdx] at h0; linear_combination h0
  have hs := sqrt37C_sq
  have hbd := sqrt37C_re_bounds
  fin_cases s <;> dsimp [S0Pt, evalV3Dx, evalV3Dy, c0, qfDx, qfDy] at hnum
  · norm_num at hnum
  · have heq : (3 * 1 ^ 2 + 2 * 0 * ((11 + sqrt37C) / 6) * 1 + 3 * 0 * ((11 + sqrt37C) / 6) ^ 2 +
        (-3) * ((7 + sqrt37C) / 2) * 1 + 2 * 0 * ((7 + sqrt37C) / 2) * ((11 + sqrt37C) / 6) +
        0 * ((7 + sqrt37C) / 2) ^ 2) *
        (3 * ((7 + sqrt37C) / 2) ^ 2 * 1 - 2 * ((7 + sqrt37C) / 2) * ((11 + sqrt37C) / 6) ^ 2 -
          6 * ((7 + sqrt37C) / 2) * 1 ^ 2 + ((11 + sqrt37C) / 6) ^ 3 + 2 * ((11 + sqrt37C) / 6) * 1 ^ 2 + 1 ^ 3) -
        (1 * 1 ^ 2 + (-3) * ((11 + sqrt37C) / 6) * 1 + 0 * ((11 + sqrt37C) / 6) ^ 2 +
          2 * 1 * ((7 + sqrt37C) / 2) * 1 + 2 * 0 * ((7 + sqrt37C) / 2) * ((11 + sqrt37C) / 6) +
          3 * 0 * ((7 + sqrt37C) / 2) ^ 2) *
        (-2 * ((7 + sqrt37C) / 2) ^ 2 * ((11 + sqrt37C) / 6) + 3 * ((7 + sqrt37C) / 2) * ((11 + sqrt37C) / 6) ^ 2 +
          2 * ((7 + sqrt37C) / 2) * 1 ^ 2 + 2 * ((11 + sqrt37C) / 6) * 1 ^ 2 - 3 * 1 ^ 3) =
        ((1517 / 18 : ℚ) : ℂ) + ((247 / 18 : ℚ) : ℂ) * sqrt37C := by
      push_cast; linear_combination ((4 * sqrt37C ^ 2 + 41 * sqrt37C + 199) / 72) * hs
    rw [heq] at hnum
    exact sqrt37C_add_ne_zero (a := 1517 / 18) (b := 247 / 18) (by push_cast; linarith) hnum
  · have heq : (3 * 1 ^ 2 + 2 * 0 * ((11 - sqrt37C) / 6) * 1 + 3 * 0 * ((11 - sqrt37C) / 6) ^ 2 +
        (-3) * ((7 - sqrt37C) / 2) * 1 + 2 * 0 * ((7 - sqrt37C) / 2) * ((11 - sqrt37C) / 6) +
        0 * ((7 - sqrt37C) / 2) ^ 2) *
        (3 * ((7 - sqrt37C) / 2) ^ 2 * 1 - 2 * ((7 - sqrt37C) / 2) * ((11 - sqrt37C) / 6) ^ 2 -
          6 * ((7 - sqrt37C) / 2) * 1 ^ 2 + ((11 - sqrt37C) / 6) ^ 3 + 2 * ((11 - sqrt37C) / 6) * 1 ^ 2 + 1 ^ 3) -
        (1 * 1 ^ 2 + (-3) * ((11 - sqrt37C) / 6) * 1 + 0 * ((11 - sqrt37C) / 6) ^ 2 +
          2 * 1 * ((7 - sqrt37C) / 2) * 1 + 2 * 0 * ((7 - sqrt37C) / 2) * ((11 - sqrt37C) / 6) +
          3 * 0 * ((7 - sqrt37C) / 2) ^ 2) *
        (-2 * ((7 - sqrt37C) / 2) ^ 2 * ((11 - sqrt37C) / 6) + 3 * ((7 - sqrt37C) / 2) * ((11 - sqrt37C) / 6) ^ 2 +
          2 * ((7 - sqrt37C) / 2) * 1 ^ 2 + 2 * ((11 - sqrt37C) / 6) * 1 ^ 2 - 3 * 1 ^ 3) =
        ((1517 / 18 : ℚ) : ℂ) + ((-247 / 18 : ℚ) : ℂ) * sqrt37C := by
      push_cast; linear_combination ((4 * sqrt37C ^ 2 - 41 * sqrt37C + 199) / 72) * hs
    rw [heq] at hnum
    exact sqrt37C_add_ne_zero (a := 1517 / 18) (b := -247 / 18) (by push_cast; linarith) hnum

lemma qfDiscY_base_ne_zero :
    qfDiscY 0 ≠ 0 ∧ qfDiscY 1 ≠ 0 ∧ qfDiscY (-1) ≠ 0 ∧ qfDiscY (3 / 2) ≠ 0 ∧
      qfDiscY ((11 + sqrt37C) / 6) ≠ 0 ∧ qfDiscY ((11 - sqrt37C) / 6) ≠ 0 := by
  have hs := sqrt37C_sq
  have hbd := sqrt37C_re_bounds
  refine ⟨by norm_num [qfDiscY], by norm_num [qfDiscY], by norm_num [qfDiscY],
    by norm_num [qfDiscY], ?_, ?_⟩
  · have heq : qfDiscY ((11 + sqrt37C) / 6) =
        ((103184432 / 59049 : ℚ) : ℂ) + ((16956532 / 59049 : ℚ) : ℂ) * sqrt37C := by
      unfold qfDiscY; push_cast
      linear_combination ((sqrt37C ^ 8 + 86 * sqrt37C ^ 7 + 3610 * sqrt37C ^ 6 + 91478 * sqrt37C ^ 5 +
        1521796 * sqrt37C ^ 4 + 16971122 * sqrt37C ^ 3 + 126282310 * sqrt37C ^ 2 +
        654753122 * sqrt37C + 3067856539) / 60466176) * hs
    rw [heq]
    exact sqrt37C_add_ne_zero (a := 103184432 / 59049) (b := 16956532 / 59049) (by push_cast; linarith)
  · have heq : qfDiscY ((11 - sqrt37C) / 6) =
        ((103184432 / 59049 : ℚ) : ℂ) + ((-16956532 / 59049 : ℚ) : ℂ) * sqrt37C := by
      unfold qfDiscY; push_cast
      linear_combination ((sqrt37C ^ 8 - 86 * sqrt37C ^ 7 + 3610 * sqrt37C ^ 6 - 91478 * sqrt37C ^ 5 +
        1521796 * sqrt37C ^ 4 - 16971122 * sqrt37C ^ 3 + 126282310 * sqrt37C ^ 2 -
        654753122 * sqrt37C + 3067856539) / 60466176) * hs
    rw [heq]
    exact sqrt37C_add_ne_zero (a := 103184432 / 59049) (b := -16956532 / 59049) (by push_cast; linarith)

set_option maxHeartbeats 400000 in
/-- `cubicDetPoly c0` evaluates to `18 ≠ 0` at `y = 2`, so `cubicDetPoly c ≠ 0` near `c0`! -/
lemma cubicDetPoly_c0_eval_two : (cubicDetPoly c0).eval 2 = 18 := by
  obtain ⟨r₀, r₁, r₂, hfac, ha2, ha1, ha0⟩ := qfAtY_exists_roots 2
  rw [cubicDetPoly_eval_roots c0 2 r₀ r₁ r₂ hfac ha2 ha1 ha0]
  simp only [evalV3_c0_factor]
  have h1 : (r₀ - 1) * (r₁ - 1) * (r₂ - 1) = -6 := by
    have hv := qfAtY_eval 1 2
    rw [hfac] at hv
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hv
    unfold qfPoly at hv; linear_combination -hv
  have h4 : (r₀ - 4) * (r₁ - 4) * (r₂ - 4) = -3 := by
    have hv := qfAtY_eval 4 2
    rw [hfac] at hv
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hv
    unfold qfPoly at hv; linear_combination -hv
  calc 1 * (r₀ - 1) * (r₀ - 3 * 2 + 2 * 1) * (1 * (r₁ - 1) * (r₁ - 3 * 2 + 2 * 1)) *
        (1 * (r₂ - 1) * (r₂ - 3 * 2 + 2 * 1))
      = ((r₀ - 1) * (r₁ - 1) * (r₂ - 1)) * ((r₀ - 4) * (r₁ - 4) * (r₂ - 4)) := by ring
    _ = (-6) * (-3) := by rw [h1, h4]
    _ = 18 := by norm_num

lemma cubicDetPoly_eval_continuous (y : ℂ) : Continuous (fun c : Fin 10 → ℂ => (cubicDetPoly c).eval y) := by
  obtain ⟨r₀, r₁, r₂, hfac, ha2, ha1, ha0⟩ := qfAtY_exists_roots y
  have hrew : (fun c : Fin 10 → ℂ => (cubicDetPoly c).eval y) =
      fun c => evalV3 c r₀ y 1 * evalV3 c r₁ y 1 * evalV3 c r₂ y 1 :=
    funext fun c => cubicDetPoly_eval_roots c y r₀ r₁ r₂ hfac ha2 ha1 ha0
  rw [hrew]
  have h1 : ∀ x : ℂ, Continuous (fun c : Fin 10 → ℂ => evalV3 c x y 1) := fun x => by
    have hsum : (fun c : Fin 10 → ℂ => evalV3 c x y 1) = fun c => ∑ k : Fin 10, c k * mon3 k x y 1 :=
      funext fun c => evalV3_eq_sum_mon3 c x y 1
    rw [hsum]
    refine Finset.induction_on Finset.univ continuous_const fun k s hk ih => ?_
    have hrew' : (fun c : Fin 10 → ℂ => ∑ i ∈ insert k s, c i * mon3 i x y 1) =
        fun c => c k * mon3 k x y 1 + ∑ i ∈ s, c i * mon3 i x y 1 :=
      funext fun c => Finset.sum_insert hk
    rw [hrew']
    exact ((continuous_apply k).mul continuous_const).add ih
  exact ((h1 r₀).mul (h1 r₁)).mul (h1 r₂)

/-- Exact integer matrix `MF0_int` (columns `k = 1..9` at `(0, 0)`) and its exact `24 • MF0⁻¹`. -/
def MF0Int : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 1, 1, 1, 1, 1, 1, 1, 1;
     5, 4, 3, 4, 3, 2, 2, 1, 0;
     0, 0, 1, 0, 0, 1, 0, 1, 1;
     0, 0, 0, 1, 0, 0, 1, 0, 1;
     12, 18, 27, 20, 30, 45, 50, 75, 125]

def MF0AdjInt : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-90, -30, 6, -6, -150, 30, 0, -10, 2;
     0, 0, 0, 24, 0, 0, 0, 0, 0;
     0, 0, 24, 0, 0, 0, 0, 0, 0;
     102, 42, -18, -6, 114, -18, 12, 22, -2;
     114, 30, -6, -18, 174, -30, -24, -14, -2;
     -24, -24, -24, 0, 0, 0, 24, 0, 0;
     -126, -42, 18, 6, -114, 18, -12, 2, 2;
     0, 24, 0, 0, 0, 0, 0, 0, 0;
     24, 0, 0, 0, 0, 0, 0, 0, 0]

lemma MF0Int_mul_adj : MF0Int * MF0AdjInt = Matrix.diagonal (fun _ : Fin 9 => (24 : ℤ)) := by
  decide +kernel

lemma MF0Int_det_ne_zero : (MF0Int.map (Int.castRingHom ℂ)).det ≠ 0 := by
  intro h0
  have h1 := congrArg (fun M : Matrix (Fin 9) (Fin 9) ℤ => (M.map (Int.castRingHom ℂ)).det) MF0Int_mul_adj
  rw [Matrix.map_mul, Matrix.det_mul, h0, zero_mul] at h1
  have h2 : ((Matrix.diagonal (fun _ : Fin 9 => (24 : ℤ))).map (Int.castRingHom ℂ)).det = (24 : ℂ) ^ 9 := by
    have : (Matrix.diagonal (fun _ : Fin 9 => (24 : ℤ))).map (Int.castRingHom ℂ) =
        Matrix.diagonal (fun _ : Fin 9 => (24 : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [this, Matrix.det_diagonal]; norm_num
  rw [h2] at h1
  norm_num at h1

/-- Exact `ℤ[√37]` decomposition of `216 * MG0` and `2442 * MG0⁻¹`. -/
def MG0AInt : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 216;
     0, 0, 216, 0, 0, 0, 0, 0, 0;
     216, 216, 216, 216, 216, 216, 216, 216, 216;
     0, 0, 216, 0, 0, 216, 0, 216, 216;
     0, 0, 0, 216, 0, 0, 216, 0, 216;
     2592, 3888, 5832, 4320, 6480, 9720, 10800, 16200, 27000;
     -216, 216, -216, 216, -216, 216, 216, -216, 216;
     396, 948, 2552, 756, 2052, 5760, 4644, 13176, 30240;
     396, 948, 2552, 756, 2052, 5760, 4644, 13176, 30240]

def MG0BInt : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0;
     36, 132, 400, 108, 324, 936, 756, 2160, 4968;
     -36, -132, -400, -108, -324, -936, -756, -2160, -4968]

def MG0InvAInt : Matrix (Fin 9) (Fin 9) ℤ :=
  !![4884, -3256, -8547, 2442, 1628, 185, -814, 4958, 4958;
     -7326, 3256, 3663, -3663, -2442, -111, 1221, -777, -777;
     0, 2442, 0, 0, 0, 0, 0, 0, 0;
     -4884, 0, 8547, 0, 1628, -259, 0, -3441, -3441;
     4884, 0, 7326, -1221, -1628, -74, -407, -4181, -4181;
     7326, -3256, -2442, 3663, 0, 111, 0, 777, 777;
     2442, 0, -8547, 0, 814, 259, 0, 3441, 3441;
     -9768, 814, 2442, -1221, 0, -111, 0, -777, -777;
     2442, 0, 0, 0, 0, 0, 0, 0, 0]

def MG0InvBInt : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, -829, 829;
     0, 0, 0, 0, 0, 0, 0, 141, -141;
     0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 582, -582;
     0, 0, 0, 0, 0, 0, 0, 688, -688;
     0, 0, 0, 0, 0, 0, 0, -141, 141;
     0, 0, 0, 0, 0, 0, 0, -582, 582;
     0, 0, 0, 0, 0, 0, 0, 141, -141;
     0, 0, 0, 0, 0, 0, 0, 0, 0]

lemma MG0_int_mul_real :
    MG0AInt * MG0InvAInt + Matrix.of (fun i j => (37 : ℤ) * (MG0BInt * MG0InvBInt) i j) =
      Matrix.diagonal (fun _ : Fin 9 => (527472 : ℤ)) := by
  decide +kernel

lemma MG0_int_mul_imag :
    MG0AInt * MG0InvBInt + MG0BInt * MG0InvAInt = 0 := by
  decide +kernel

/-- The `9 × 9` matrix `MG0` for `(P₀, P₁, P₄, P₂, P₃, P₆, P₅, S₁, S₂)` has nonzero determinant! -/
noncomputable def MG0Mat : Matrix (Fin 9) (Fin 9) ℂ :=
  ((216 : ℂ)⁻¹) • (MG0AInt.map (Int.castRingHom ℂ) + sqrt37C • MG0BInt.map (Int.castRingHom ℂ))

lemma MG0Mat_det_ne_zero : MG0Mat.det ≠ 0 := by
  let InvMat : Matrix (Fin 9) (Fin 9) ℂ :=
    MG0InvAInt.map (Int.castRingHom ℂ) + sqrt37C • MG0InvBInt.map (Int.castRingHom ℂ)
  have hprod : ((216 : ℂ) • MG0Mat) * InvMat = Matrix.diagonal (fun _ : Fin 9 => (527472 : ℂ)) := by
    have h216 : (216 : ℂ) • MG0Mat =
        MG0AInt.map (Int.castRingHom ℂ) + sqrt37C • MG0BInt.map (Int.castRingHom ℂ) := by
      dsimp only [MG0Mat]; rw [smul_smul]; norm_num
    rw [h216]
    dsimp only [InvMat]
    have hR := congrArg (Matrix.map · (Int.castRingHom ℂ)) MG0_int_mul_real
    have hI := congrArg (Matrix.map · (Int.castRingHom ℂ)) MG0_int_mul_imag
    have hR' : MG0AInt.map (Int.castRingHom ℂ) * MG0InvAInt.map (Int.castRingHom ℂ) +
        (37 : ℂ) • (MG0BInt.map (Int.castRingHom ℂ) * MG0InvBInt.map (Int.castRingHom ℂ)) =
        Matrix.diagonal (fun _ : Fin 9 => (527472 : ℂ)) := by
      ext i j
      have := congrFun (congrFun hR i) j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.of_apply, Matrix.diagonal_apply, Int.coe_castRingHom, smul_eq_mul] at this ⊢
      by_cases hij : i = j <;> simp only [hij, ↓reduceIte] at this ⊢ <;> exact_mod_cast this
    have hI' : MG0AInt.map (Int.castRingHom ℂ) * MG0InvBInt.map (Int.castRingHom ℂ) +
        MG0BInt.map (Int.castRingHom ℂ) * MG0InvAInt.map (Int.castRingHom ℂ) = 0 := by
      ext i j
      have := congrFun (congrFun hI i) j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
        Int.coe_castRingHom] at this ⊢
      exact_mod_cast this
    calc (MG0AInt.map (Int.castRingHom ℂ) + sqrt37C • MG0BInt.map (Int.castRingHom ℂ)) *
          (MG0InvAInt.map (Int.castRingHom ℂ) + sqrt37C • MG0InvBInt.map (Int.castRingHom ℂ))
        = (MG0AInt.map (Int.castRingHom ℂ) * MG0InvAInt.map (Int.castRingHom ℂ) +
            (sqrt37C ^ 2) • (MG0BInt.map (Int.castRingHom ℂ) * MG0InvBInt.map (Int.castRingHom ℂ))) +
          sqrt37C • (MG0AInt.map (Int.castRingHom ℂ) * MG0InvBInt.map (Int.castRingHom ℂ) +
            MG0BInt.map (Int.castRingHom ℂ) * MG0InvAInt.map (Int.castRingHom ℂ)) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            sq, smul_add]
          abel
      _ = Matrix.diagonal (fun _ : Fin 9 => (527472 : ℂ)) := by rw [sqrt37C_sq, hR', hI', smul_zero, add_zero]
  intro h0
  have hd := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_smul, h0, mul_zero, zero_mul, Matrix.det_diagonal] at hd
  norm_num at hd

/-! ## 4. Explicit Canonical Charts Around `(P₀, P₁, P₄)` with Derivatives & Uniform `-1` Sign -/

/-- Explicit canonical local charts around `P₀, P₁, P₄` carrying `w₀, w₁, w₂`, their exact 1st & 2nd
derivatives at `0`, `y₀, y₁, y₂` injectivity & growth, uniform `-1` sign differential pullback,
and the local Abel–Jacobi diffeomorphism `(ajLoc, ajInv)`. -/
structure CanonicalCharts where
  r₀ : ℝ
  hr₀ : 0 < r₀
  hr₀_le : r₀ ≤ 1 / 200
  w₀ : ℂ → ℂ
  w₁ : ℂ → ℂ
  w₂ : ℂ → ℂ
  hw0_0 : w₀ 0 = 0
  hw1_0 : w₁ 0 = 0
  hw2_0 : w₂ 0 = 1
  hw0_d0 : deriv w₀ 0 = 0
  hw1_d0 : deriv w₁ 0 = 0
  hw2_d0 : deriv w₂ 0 = 2
  hw0_dd0 : deriv (deriv w₀) 0 = 2
  hw1_dd0 : deriv (deriv w₁) 0 = -2
  hw2_dd0 : deriv (deriv w₂) 0 = 2
  hw0_sm : ContDiffOn ℂ (⊤ : ℕ∞) w₀ (Metric.ball 0 r₀)
  hw1_sm : ContDiffOn ℂ (⊤ : ℕ∞) w₁ (Metric.ball 0 r₀)
  hw2_sm : ContDiffOn ℂ (⊤ : ℕ∞) w₂ (Metric.ball 0 r₀)
  hw0_on : ∀ t ∈ Metric.ball 0 r₀, qfPoly 1 t (w₀ t) = 0 ∧ qfDz 1 t (w₀ t) ≠ 0 ∧
    HasDerivAt w₀ (-(qfDy 1 t (w₀ t)) / qfDz 1 t (w₀ t)) t
  hw1_on : ∀ t ∈ Metric.ball 0 r₀, qfPoly (w₁ t) 1 t = 0 ∧ qfDx (w₁ t) 1 t ≠ 0 ∧
    HasDerivAt w₁ (-(qfDz (w₁ t) 1 t) / qfDx (w₁ t) 1 t) t
  hw2_on : ∀ t ∈ Metric.ball 0 r₀, qfPoly 1 (1 + t) (w₂ t) = 0 ∧ qfDz 1 (1 + t) (w₂ t) ≠ 0 ∧
    HasDerivAt w₂ (-(qfDy 1 (1 + t) (w₂ t)) / qfDz 1 (1 + t) (w₂ t)) t
  hw0_nz : ∀ t ∈ Metric.ball 0 r₀, t ≠ 0 → w₀ t ≠ 0 ∧ 100 ≤ ‖t / w₀ t‖
  hw2_nz : ∀ t ∈ Metric.ball 0 r₀, w₂ t ≠ 0 ∧ ‖(1 + t) / w₂ t - 1‖ < 1 / 20 ∧
    qfDiscY ((1 + t) / w₂ t) ≠ 0
  hy0_inj : ∀ t₁ ∈ Metric.ball 0 r₀, ∀ t₂ ∈ Metric.ball 0 r₀,
    t₁ ≠ 0 → t₂ ≠ 0 → t₁ / w₀ t₁ = t₂ / w₀ t₂ → t₁ = t₂
  hy2_inj : ∀ t₁ ∈ Metric.ball 0 r₀, ∀ t₂ ∈ Metric.ball 0 r₀,
    (1 + t₁) / w₂ t₁ = (1 + t₂) / w₂ t₂ → t₁ = t₂
  hw0_small : ∀ t ∈ Metric.ball 0 r₀, ‖w₀ t‖ < 1 / 4
  hw1_small : ∀ t ∈ Metric.ball 0 r₀, ‖w₁ t‖ < 1 / 4
  hw2_small : ∀ t ∈ Metric.ball 0 r₀, ‖w₂ t - 1‖ < 1 / 4
  hdet_noncol : ∀ t : Fin 3 → ℂ, (∀ j, t j ∈ Metric.ball 0 r₀) →
    (Matrix.of fun j i => ((match j with
      | (0 : Fin 3) => (![1, t 0, w₀ (t 0)] : Fin 3 → ℂ)
      | 1 => ![w₁ (t 1), 1, t 1]
      | 2 => ![1, 1 + t 2, w₂ (t 2)]) i)).det ≠ 0
  ε₀ : ℝ
  hε₀ : 0 < ε₀
  ajInv : (Fin 3 → ℂ) → (Fin 3 → ℂ)
  hajInv_zero : ajInv 0 = 0
  hajInv_ball : ∀ v ∈ Metric.ball (0 : Fin 3 → ℂ) ε₀, ∀ j : Fin 3, ajInv v j ∈ Metric.ball 0 r₀
  hajInv_cont : ContinuousOn ajInv (Metric.ball (0 : Fin 3 → ℂ) ε₀)
  hajInv_right : ∀ v ∈ Metric.ball (0 : Fin 3 → ℂ) ε₀,
    (fun i => ∑ j : Fin 3, holoInt (match j with
      | 0 => fun t => (![1, t, w₀ t] : Fin 3 → ℂ) i / qfDz 1 t (w₀ t)
      | 1 => fun t => (![w₁ t, 1, t] : Fin 3 → ℂ) i / qfDx (w₁ t) 1 t
      | 2 => fun t => (![1, 1 + t, w₂ t] : Fin 3 → ℂ) i / qfDz 1 (1 + t) (w₂ t)) (ajInv v j)) = v
  hajInv_left_open : ∀ t : Fin 3 → ℂ, (∀ j, t j ∈ Metric.ball 0 r₀) →
    (fun i => ∑ j : Fin 3, holoInt (match j with
      | 0 => fun s => (![1, s, w₀ s] : Fin 3 → ℂ) i / qfDz 1 s (w₀ s)
      | 1 => fun s => (![w₁ s, 1, s] : Fin 3 → ℂ) i / qfDx (w₁ s) 1 s
      | 2 => fun s => (![1, 1 + s, w₂ s] : Fin 3 → ℂ) i / qfDz 1 (1 + s) (w₂ s)) (t j)) ∈
      Metric.ball (0 : Fin 3 → ℂ) ε₀ →
    ajInv (fun i => ∑ j : Fin 3, holoInt (match j with
      | 0 => fun s => (![1, s, w₀ s] : Fin 3 → ℂ) i / qfDz 1 s (w₀ s)
      | 1 => fun s => (![w₁ s, 1, s] : Fin 3 → ℂ) i / qfDx (w₁ s) 1 s
      | 2 => fun s => (![1, 1 + s, w₂ s] : Fin 3 → ℂ) i / qfDz 1 (1 + s) (w₂ s)) (t j)) = t

lemma contDiff_qfPoly_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g h : E → ℂ} {n : WithTop ℕ∞}
    (hf : ContDiff ℂ n f) (hg : ContDiff ℂ n g) (hh : ContDiff ℂ n h) :
    ContDiff ℂ n (fun q => qfPoly (f q) (g q) (h q)) := by
  unfold qfPoly
  exact (((((((((hf.pow 3).mul hh).sub ((hf.pow 2).mul (hg.pow 2))).sub
    ((contDiff_const.mul (hf.pow 2)).mul (hh.pow 2))).add
    (hf.mul (hg.pow 3))).add
    (((contDiff_const.mul hf).mul hg).mul (hh.pow 2))).add
    (hf.mul (hh.pow 3))).add
    ((hg.pow 2).mul (hh.pow 2))).sub
    ((contDiff_const.mul hg).mul (hh.pow 3))).add (hh.pow 4)

lemma contDiffOn_qfDz_comp {f g h : ℂ → ℂ} {s : Set ℂ} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℂ n f s) (hg : ContDiffOn ℂ n g s) (hh : ContDiffOn ℂ n h s) :
    ContDiffOn ℂ n (fun t => qfDz (f t) (g t) (h t)) s := by
  unfold qfDz
  exact ((((((hf.pow 3).sub ((contDiffOn_const.mul (hf.pow 2)).mul hh)).add
    (((contDiffOn_const.mul hf).mul hg).mul hh)).add
    ((contDiffOn_const.mul hf).mul (hh.pow 2))).add
    ((contDiffOn_const.mul (hg.pow 2)).mul hh)).sub
    ((contDiffOn_const.mul hg).mul (hh.pow 2))).add
    (contDiffOn_const.mul (hh.pow 3))

lemma contDiffOn_qfDx_comp {f g h : ℂ → ℂ} {s : Set ℂ} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℂ n f s) (hg : ContDiffOn ℂ n g s) (hh : ContDiffOn ℂ n h s) :
    ContDiffOn ℂ n (fun t => qfDx (f t) (g t) (h t)) s := by
  unfold qfDx
  exact ((((((contDiffOn_const.mul (hf.pow 2)).mul hh).sub
    ((contDiffOn_const.mul hf).mul (hg.pow 2))).sub
    ((contDiffOn_const.mul hf).mul (hh.pow 2))).add
    (hg.pow 3)).add
    ((contDiffOn_const.mul hg).mul (hh.pow 2))).add (hh.pow 3)

lemma contDiffOn_evalV3_comp (c : Fin 10 → ℂ) {f g h : ℂ → ℂ} {s : Set ℂ} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℂ n f s) (hg : ContDiffOn ℂ n g s) (hh : ContDiffOn ℂ n h s) :
    ContDiffOn ℂ n (fun t => evalV3 c (f t) (g t) (h t)) s := by
  unfold evalV3
  exact (((((((((contDiffOn_const.mul (hh.pow 3)).add
    ((contDiffOn_const.mul hg).mul (hh.pow 2))).add
    ((contDiffOn_const.mul (hg.pow 2)).mul hh)).add
    (contDiffOn_const.mul (hg.pow 3))).add
    ((contDiffOn_const.mul hf).mul (hh.pow 2))).add
    (((contDiffOn_const.mul hf).mul hg).mul hh)).add
    ((contDiffOn_const.mul hf).mul (hg.pow 2))).add
    ((contDiffOn_const.mul (hf.pow 2)).mul hh)).add
    ((contDiffOn_const.mul (hf.pow 2)).mul hg)).add
    (contDiffOn_const.mul (hf.pow 3))

namespace CanonicalCharts

def γ (C : CanonicalCharts) : Fin 3 → ℂ → (Fin 3 → ℂ)
  | 0, t => ![1, t, C.w₀ t]
  | 1, t => ![C.w₁ t, 1, t]
  | 2, t => ![1, 1 + t, C.w₂ t]

noncomputable def omegaPull (C : CanonicalCharts) (j i : Fin 3) (t : ℂ) : ℂ :=
  match j with
  | 0 => C.γ 0 t i / qfDz 1 t (C.w₀ t)
  | 1 => C.γ 1 t i / qfDx (C.w₁ t) 1 t
  | 2 => C.γ 2 t i / qfDz 1 (1 + t) (C.w₂ t)

noncomputable def ajLoc (C : CanonicalCharts) (t : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  ∑ j : Fin 3, holoInt (C.omegaPull j i) (t j)

/-- Affine `(x, y)` coordinates of `γ j t` (valid when `j = 0, t ≠ 0`; `j = 1, t ≠ 0`; or `j = 2`). -/
noncomputable def aff (C : CanonicalCharts) : Fin 3 → ℂ → ℂ × ℂ
  | 0, t => (1 / C.w₀ t, t / C.w₀ t)
  | 1, t => (C.w₁ t / t, 1 / t)
  | 2, t => (1 / C.w₂ t, (1 + t) / C.w₂ t)

lemma γ_smooth (C : CanonicalCharts) (j i : Fin 3) :
    ContDiffOn ℂ (⊤ : ℕ∞) (fun t => C.γ j t i) (Metric.ball 0 C.r₀) := by
  fin_cases j <;> fin_cases i
  · exact contDiffOn_const
  · exact contDiffOn_id
  · exact C.hw0_sm
  · exact C.hw1_sm
  · exact contDiffOn_const
  · exact contDiffOn_id
  · exact contDiffOn_const
  · exact contDiffOn_const.add contDiffOn_id
  · exact C.hw2_sm

lemma mon3_γ_smooth (C : CanonicalCharts) (k : Fin 10) (j : Fin 3) :
    ContDiffOn ℂ (⊤ : ℕ∞) (fun t => mon3 k (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) (Metric.ball 0 C.r₀) := by
  have h0 := C.γ_smooth j 0; have h1 := C.γ_smooth j 1; have h2 := C.γ_smooth j 2
  fin_cases k <;> dsimp [mon3] <;> fun_prop

lemma omegaPull_smooth (C : CanonicalCharts) (j i : Fin 3) :
    ContDiffOn ℂ 1 (C.omegaPull j i) (Metric.ball 0 C.r₀) := by
  have hnum : ContDiffOn ℂ 1 (fun t => C.γ j t i) (Metric.ball 0 C.r₀) :=
    (C.γ_smooth j i).of_le (by simp)
  fin_cases j
  · refine hnum.div ?_ (fun t ht => (C.hw0_on t ht).2.1)
    exact contDiffOn_qfDz_comp contDiffOn_const contDiffOn_id (C.hw0_sm.of_le (by simp))
  · refine hnum.div ?_ (fun t ht => (C.hw1_on t ht).2.1)
    exact contDiffOn_qfDx_comp (C.hw1_sm.of_le (by simp)) contDiffOn_const contDiffOn_id
  · refine hnum.div ?_ (fun t ht => (C.hw2_on t ht).2.1)
    exact contDiffOn_qfDz_comp contDiffOn_const (contDiffOn_const.add contDiffOn_id) (C.hw2_sm.of_le (by simp))

lemma ajLoc_hasFDerivAt (C : CanonicalCharts) {t : Fin 3 → ℂ} (ht : ∀ j, t j ∈ Metric.ball 0 C.r₀) :
    HasFDerivAt C.ajLoc
      (ContinuousLinearMap.pi fun i =>
        ∑ j : Fin 3, C.omegaPull j i (t j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j) t := by
  rw [hasFDerivAt_pi]
  intro i
  refine HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun j (s : Fin 3 → ℂ) => holoInt (C.omegaPull j i) (s j))
    (A' := fun j => C.omegaPull j i (t j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j) fun j _ => ?_
  have hd := (holoInt_hasDerivAt (C.omegaPull_smooth j i) (ht j)).hasFDerivAt
  have hproj : HasFDerivAt (fun s : Fin 3 → ℂ => s j)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j) t :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).hasFDerivAt
  have hcomp := hd.comp t hproj
  have heq : (ContinuousLinearMap.toSpanSingleton ℂ (C.omegaPull j i (t j))).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j) =
      C.omegaPull j i (t j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j := by
    ext v; simp [mul_comm]
  rwa [heq] at hcomp

/-- Exact affine pullback identity: `(omegaNum i / qfDx) * y'(t) = - omegaPull j i t` on ALL 3 charts! -/
lemma omegaPull_eq_neg_affine (C : CanonicalCharts) (j i : Fin 3) {t : ℂ} (ht : t ∈ Metric.ball 0 C.r₀)
    (hnz : j = 0 → t ≠ 0) (hnz1 : j = 1 → t ≠ 0) :
    HasDerivAt (fun s => (C.aff j s).2)
      (match j with
       | 0 => -(qfDx 1 t (C.w₀ t)) / (C.w₀ t ^ 2 * qfDz 1 t (C.w₀ t))
       | 1 => -(1 / t ^ 2)
       | 2 => -(qfDx 1 (1 + t) (C.w₂ t)) / (C.w₂ t ^ 2 * qfDz 1 (1 + t) (C.w₂ t))) t ∧
    (omegaNum i (C.aff j t).1 (C.aff j t).2 1 / qfDx (C.aff j t).1 (C.aff j t).2 1) *
      deriv (fun s => (C.aff j s).2) t = - C.omegaPull j i t := by
  have heuler : ∀ x y z : ℂ, qfPoly x y z = 0 →
      x * qfDx x y z + y * qfDy x y z + z * qfDz x y z = 0 := fun x y z h => by
    unfold qfPoly qfDx qfDy qfDz at *; linear_combination 4 * h
  have hom_om : ∀ (c x y z : ℂ), omegaNum i (c * x) (c * y) (c * z) = c * omegaNum i x y z := by
    intro c x y z; fin_cases i <;> simp [omegaNum]
  have hom_dx : ∀ (c x y z : ℂ), qfDx (c * x) (c * y) (c * z) = c ^ 3 * qfDx x y z := by
    intro c x y z; unfold qfDx; ring
  match j with
  | 0 =>
    have ht0 : t ≠ 0 := hnz rfl
    have hw_nz : C.w₀ t ≠ 0 := (C.hw0_nz t ht ht0).1
    have hdz : qfDz 1 t (C.w₀ t) ≠ 0 := (C.hw0_on t ht).2.1
    have hq : qfPoly 1 t (C.w₀ t) = 0 := (C.hw0_on t ht).1
    have hwd : HasDerivAt C.w₀ (-(qfDy 1 t (C.w₀ t)) / qfDz 1 t (C.w₀ t)) t := (C.hw0_on t ht).2.2
    have hyd : HasDerivAt (fun s => s / C.w₀ s)
        (-(qfDx 1 t (C.w₀ t)) / (C.w₀ t ^ 2 * qfDz 1 t (C.w₀ t))) t := by
      refine ((hasDerivAt_id t).div hwd hw_nz).congr_deriv ?_
      have he := heuler 1 t (C.w₀ t) hq
      simp only [id_eq]
      field_simp [hw_nz, hdz]
      linear_combination he
    refine ⟨hyd, ?_⟩
    dsimp only [aff, omegaPull]
    rw [hyd.deriv]
    have hdx_aff : qfDx (1 / C.w₀ t) (t / C.w₀ t) 1 ≠ 0 :=
      qfDx_ne_zero_of_large_y (C.hw0_nz t ht ht0).2 (1 / C.w₀ t) (by
        have hsc : qfPoly ((C.w₀ t)⁻¹ * 1) ((C.w₀ t)⁻¹ * t) ((C.w₀ t)⁻¹ * C.w₀ t) =
            (C.w₀ t)⁻¹ ^ 4 * qfPoly 1 t (C.w₀ t) := by unfold qfPoly; ring
        have hrew1 : (C.w₀ t)⁻¹ * 1 = 1 / C.w₀ t := by field_simp [hw_nz]
        have hrew2 : (C.w₀ t)⁻¹ * t = t / C.w₀ t := by field_simp [hw_nz]
        have hrew3 : (C.w₀ t)⁻¹ * C.w₀ t = 1 := inv_mul_cancel₀ hw_nz
        rw [hrew1, hrew2, hrew3, hq, mul_zero] at hsc; exact hsc)
    have hdx_eq : qfDx (1 / C.w₀ t) (t / C.w₀ t) 1 = (C.w₀ t)⁻¹ ^ 3 * qfDx 1 t (C.w₀ t) := by
      have := hom_dx (C.w₀ t)⁻¹ 1 t (C.w₀ t)
      have h1 : (C.w₀ t)⁻¹ * 1 = 1 / C.w₀ t := by field_simp [hw_nz]
      have h2 : (C.w₀ t)⁻¹ * t = t / C.w₀ t := by field_simp [hw_nz]
      have h3 : (C.w₀ t)⁻¹ * C.w₀ t = 1 := inv_mul_cancel₀ hw_nz
      rwa [h1, h2, h3] at this
    have hdx_orig : qfDx 1 t (C.w₀ t) ≠ 0 := fun h0 => hdx_aff (by rw [hdx_eq, h0, mul_zero])
    have hom_eq : omegaNum i (1 / C.w₀ t) (t / C.w₀ t) 1 = (C.w₀ t)⁻¹ * C.γ 0 t i := by
      have := hom_om (C.w₀ t)⁻¹ 1 t (C.w₀ t)
      have h1 : (C.w₀ t)⁻¹ * 1 = 1 / C.w₀ t := by field_simp [hw_nz]
      have h2 : (C.w₀ t)⁻¹ * t = t / C.w₀ t := by field_simp [hw_nz]
      have h3 : (C.w₀ t)⁻¹ * C.w₀ t = 1 := inv_mul_cancel₀ hw_nz
      rw [h1, h2, h3] at this
      rw [this]; fin_cases i <;> simp [omegaNum, γ]
    rw [hom_eq, hdx_eq]
    field_simp [hw_nz, hdz, hdx_orig]
  | 1 =>
    have ht1 : t ≠ 0 := hnz1 rfl
    have hdx_orig : qfDx (C.w₁ t) 1 t ≠ 0 := (C.hw1_on t ht).2.1
    have hyd : HasDerivAt (fun s => (1 : ℂ) / s) (-(1 / t ^ 2)) t := by
      refine ((hasDerivAt_const t (1 : ℂ)).div (hasDerivAt_id t) ht1).congr_deriv ?_
      simp only [id_eq]; field_simp [ht1]; ring
    refine ⟨hyd, ?_⟩
    dsimp only [aff, omegaPull]
    rw [hyd.deriv]
    have hdx_eq : qfDx (C.w₁ t / t) (1 / t) 1 = t⁻¹ ^ 3 * qfDx (C.w₁ t) 1 t := by
      have := hom_dx t⁻¹ (C.w₁ t) 1 t
      have h1 : t⁻¹ * C.w₁ t = C.w₁ t / t := by field_simp [ht1]
      have h2 : t⁻¹ * 1 = 1 / t := by field_simp [ht1]
      have h3 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht1
      rwa [h1, h2, h3] at this
    have hom_eq : omegaNum i (C.w₁ t / t) (1 / t) 1 = t⁻¹ * C.γ 1 t i := by
      have := hom_om t⁻¹ (C.w₁ t) 1 t
      have h1 : t⁻¹ * C.w₁ t = C.w₁ t / t := by field_simp [ht1]
      have h2 : t⁻¹ * 1 = 1 / t := by field_simp [ht1]
      have h3 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht1
      rw [h1, h2, h3] at this
      rw [this]; fin_cases i <;> simp [omegaNum, γ]
    rw [hom_eq, hdx_eq]
    field_simp [ht1, hdx_orig]
  | 2 =>
    have hw_nz : C.w₂ t ≠ 0 := (C.hw2_nz t ht).1
    have hdz : qfDz 1 (1 + t) (C.w₂ t) ≠ 0 := (C.hw2_on t ht).2.1
    have hq : qfPoly 1 (1 + t) (C.w₂ t) = 0 := (C.hw2_on t ht).1
    have hwd : HasDerivAt C.w₂ (-(qfDy 1 (1 + t) (C.w₂ t)) / qfDz 1 (1 + t) (C.w₂ t)) t := (C.hw2_on t ht).2.2
    have hyd : HasDerivAt (fun s => (1 + s) / C.w₂ s)
        (-(qfDx 1 (1 + t) (C.w₂ t)) / (C.w₂ t ^ 2 * qfDz 1 (1 + t) (C.w₂ t))) t := by
      have hnum : HasDerivAt (fun s : ℂ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      refine (hnum.div hwd hw_nz).congr_deriv ?_
      have he := heuler 1 (1 + t) (C.w₂ t) hq
      field_simp [hw_nz, hdz]
      linear_combination he
    refine ⟨hyd, ?_⟩
    dsimp only [aff, omegaPull]
    rw [hyd.deriv]
    have hdx_aff : qfDx (1 / C.w₂ t) ((1 + t) / C.w₂ t) 1 ≠ 0 :=
      qfDx_ne_zero_of_qfDiscY_ne_zero (C.hw2_nz t ht).2.2 (1 / C.w₂ t) (by
        have hsc : qfPoly ((C.w₂ t)⁻¹ * 1) ((C.w₂ t)⁻¹ * (1 + t)) ((C.w₂ t)⁻¹ * C.w₂ t) =
            (C.w₂ t)⁻¹ ^ 4 * qfPoly 1 (1 + t) (C.w₂ t) := by unfold qfPoly; ring
        have h1 : (C.w₂ t)⁻¹ * 1 = 1 / C.w₂ t := by field_simp [hw_nz]
        have h2 : (C.w₂ t)⁻¹ * (1 + t) = (1 + t) / C.w₂ t := by field_simp [hw_nz]
        have h3 : (C.w₂ t)⁻¹ * C.w₂ t = 1 := inv_mul_cancel₀ hw_nz
        rw [h1, h2, h3, hq, mul_zero] at hsc; exact hsc)
    have hdx_eq : qfDx (1 / C.w₂ t) ((1 + t) / C.w₂ t) 1 = (C.w₂ t)⁻¹ ^ 3 * qfDx 1 (1 + t) (C.w₂ t) := by
      have := hom_dx (C.w₂ t)⁻¹ 1 (1 + t) (C.w₂ t)
      have h1 : (C.w₂ t)⁻¹ * 1 = 1 / C.w₂ t := by field_simp [hw_nz]
      have h2 : (C.w₂ t)⁻¹ * (1 + t) = (1 + t) / C.w₂ t := by field_simp [hw_nz]
      have h3 : (C.w₂ t)⁻¹ * C.w₂ t = 1 := inv_mul_cancel₀ hw_nz
      rwa [h1, h2, h3] at this
    have hdx_orig : qfDx 1 (1 + t) (C.w₂ t) ≠ 0 := fun h0 => hdx_aff (by rw [hdx_eq, h0, mul_zero])
    have hom_eq : omegaNum i (1 / C.w₂ t) ((1 + t) / C.w₂ t) 1 = (C.w₂ t)⁻¹ * C.γ 2 t i := by
      have := hom_om (C.w₂ t)⁻¹ 1 (1 + t) (C.w₂ t)
      have h1 : (C.w₂ t)⁻¹ * 1 = 1 / C.w₂ t := by field_simp [hw_nz]
      have h2 : (C.w₂ t)⁻¹ * (1 + t) = (1 + t) / C.w₂ t := by field_simp [hw_nz]
      have h3 : (C.w₂ t)⁻¹ * C.w₂ t = 1 := inv_mul_cancel₀ hw_nz
      rw [h1, h2, h3] at this
      rw [this]; fin_cases i <;> simp [omegaNum, γ]
    rw [hom_eq, hdx_eq]
    field_simp [hw_nz, hdz, hdx_orig]

/-- Exact 1st and 2nd derivatives of `F₀ ∘ γ_j` at `t = 0`:
`F₀(γ_j)(0) = 0`, `(F₀ ∘ γ_j)'(0) = 0`, `(F₀ ∘ γ_j)''(0) = (2, 6, -4)`. -/
lemma F0_γ_derivs (C : CanonicalCharts) (j : Fin 3) :
    evalV3 c0 (C.γ j 0 0) (C.γ j 0 1) (C.γ j 0 2) = 0 ∧
    deriv (fun t => evalV3 c0 (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) 0 = 0 ∧
    deriv (deriv (fun t => evalV3 c0 (C.γ j t 0) (C.γ j t 1) (C.γ j t 2))) 0 =
      match j with | 0 => 2 | 1 => 6 | 2 => -4 := by
  have hhd_poly : ∀ (w : ℂ → ℂ) (w0 w' w'' : ℂ) (h0 : w 0 = w0) (hd : deriv w 0 = w')
      (hdd : deriv (deriv w) 0 = w'') (hsm : ContDiffOn ℂ (⊤ : ℕ∞) w (Metric.ball 0 C.r₀)),
      HasDerivAt w w' 0 ∧ HasDerivAt (deriv w) w'' 0 := by
    intro w w0 w' w'' _ hd hdd hsm
    have hw' : ContDiffOn ℂ 1 (deriv w) (Metric.ball 0 C.r₀) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : ℕ∞)) Metric.isOpen_ball).mp
        (hsm.of_le (by norm_cast))).2.2
    refine ⟨((hsm.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self C.hr₀))).hasDerivAt.congr_deriv hd,
      ((hw'.differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self C.hr₀))).hasDerivAt.congr_deriv hdd⟩
  match j with
  | 0 =>
    obtain ⟨hw0', hw0''⟩ := hhd_poly C.w₀ 0 0 2 C.hw0_0 C.hw0_d0 C.hw0_dd0 C.hw0_sm
    have hev : (fun t => evalV3 c0 (C.γ 0 t 0) (C.γ 0 t 1) (C.γ 0 t 2)) =
        fun t => C.w₀ t * (1 - C.w₀ t) * (1 - 3 * t + 2 * C.w₀ t) := by
      ext t; simp [γ, evalV3_c0_factor]
    rw [hev]
    have hd_all : ∀ t ∈ Metric.ball 0 C.r₀,
        HasDerivAt (fun s => C.w₀ s * (1 - C.w₀ s) * (1 - 3 * s + 2 * C.w₀ s))
          ((deriv C.w₀ t * (1 - C.w₀ t) + C.w₀ t * (-deriv C.w₀ t)) * (1 - 3 * t + 2 * C.w₀ t) +
            C.w₀ t * (1 - C.w₀ t) * (-3 + 2 * deriv C.w₀ t)) t := by
      intro t ht
      have hwt := ((C.hw0_sm.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht)).hasDerivAt
      have h1 := (hasDerivAt_const t (1 : ℂ)).sub hwt
      have h2 := ((hasDerivAt_const t (1 : ℂ)).sub ((hasDerivAt_id t).const_mul 3)).add (hwt.const_mul 2)
      exact ((hwt.mul h1).mul h2).congr_deriv (by simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, id_eq]; ring)
    have hd0 := hd_all 0 (Metric.mem_ball_self C.hr₀)
    have hd_eq : deriv (fun s => C.w₀ s * (1 - C.w₀ s) * (1 - 3 * s + 2 * C.w₀ s)) =ᶠ[𝓝 0]
        fun t => (deriv C.w₀ t * (1 - C.w₀ t) + C.w₀ t * (-deriv C.w₀ t)) * (1 - 3 * t + 2 * C.w₀ t) +
          C.w₀ t * (1 - C.w₀ t) * (-3 + 2 * deriv C.w₀ t) := by
      filter_upwards [Metric.ball_mem_nhds 0 C.hr₀] with t ht; exact (hd_all t ht).deriv
    have hdd0 : HasDerivAt (fun t => (deriv C.w₀ t * (1 - C.w₀ t) + C.w₀ t * (-deriv C.w₀ t)) *
        (1 - 3 * t + 2 * C.w₀ t) + C.w₀ t * (1 - C.w₀ t) * (-3 + 2 * deriv C.w₀ t)) 2 0 := by
      have ha := (hw0''.mul ((hasDerivAt_const 0 (1 : ℂ)).sub hw0')).add (hw0'.mul hw0''.neg)
      have hb := ((hasDerivAt_const 0 (1 : ℂ)).sub ((hasDerivAt_id 0).const_mul 3)).add (hw0'.const_mul 2)
      have hc := (hw0'.mul ((hasDerivAt_const 0 (1 : ℂ)).sub hw0')).mul
        ((hasDerivAt_const 0 (-3 : ℂ)).add (hw0''.const_mul 2))
      exact ((ha.mul hb).add hc).congr_deriv (by simp [C.hw0_0, C.hw0_d0])
    exact ⟨by rw [evalV3_c0_factor]; simp [γ, C.hw0_0], by rw [hd0.deriv, C.hw0_0, C.hw0_d0]; ring,
      (hdd0.congr_of_eventuallyEq hd_eq).deriv⟩
  | 1 =>
    obtain ⟨hw1', hw1''⟩ := hhd_poly C.w₁ 0 0 (-2) C.hw1_0 C.hw1_d0 C.hw1_dd0 C.hw1_sm
    have hev : (fun t => evalV3 c0 (C.γ 1 t 0) (C.γ 1 t 1) (C.γ 1 t 2)) =
        fun t => t * (C.w₁ t - t) * (C.w₁ t - 3 + 2 * t) := by
      ext t; simp [γ, evalV3_c0_factor]
    rw [hev]
    have hd_all : ∀ t ∈ Metric.ball 0 C.r₀,
        HasDerivAt (fun s => s * (C.w₁ s - s) * (C.w₁ s - 3 + 2 * s))
          (((C.w₁ t - t) + t * (deriv C.w₁ t - 1)) * (C.w₁ t - 3 + 2 * t) +
            t * (C.w₁ t - t) * (deriv C.w₁ t + 2)) t := by
      intro t ht
      have hwt := ((C.hw1_sm.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht)).hasDerivAt
      have h1 := hwt.sub (hasDerivAt_id t)
      have h2 := (hwt.sub_const 3).add ((hasDerivAt_id t).const_mul 2)
      exact (((hasDerivAt_id t).mul h1).mul h2).congr_deriv (by simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, id_eq]; ring)
    have hd0 := hd_all 0 (Metric.mem_ball_self C.hr₀)
    have hd_eq : deriv (fun s => s * (C.w₁ s - s) * (C.w₁ s - 3 + 2 * s)) =ᶠ[𝓝 0]
        fun t => ((C.w₁ t - t) + t * (deriv C.w₁ t - 1)) * (C.w₁ t - 3 + 2 * t) +
          t * (C.w₁ t - t) * (deriv C.w₁ t + 2) := by
      filter_upwards [Metric.ball_mem_nhds 0 C.hr₀] with t ht; exact (hd_all t ht).deriv
    have hdd0 : HasDerivAt (fun t => ((C.w₁ t - t) + t * (deriv C.w₁ t - 1)) * (C.w₁ t - 3 + 2 * t) +
        t * (C.w₁ t - t) * (deriv C.w₁ t + 2)) 6 0 := by
      have ha := (hw1'.sub (hasDerivAt_id 0)).add ((hasDerivAt_id 0).mul (hw1''.sub_const 1))
      have hb := (hw1'.sub_const 3).add ((hasDerivAt_id 0).const_mul 2)
      have hc := ((hasDerivAt_id 0).mul (hw1'.sub (hasDerivAt_id 0))).mul (hw1''.add_const 2)
      exact ((ha.mul hb).add hc).congr_deriv (by simp [C.hw1_0, C.hw1_d0]; ring)
    exact ⟨by rw [evalV3_c0_factor]; simp [γ, C.hw1_0], by rw [hd0.deriv, C.hw1_0, C.hw1_d0]; ring,
      (hdd0.congr_of_eventuallyEq hd_eq).deriv⟩
  | 2 =>
    obtain ⟨hw2', hw2''⟩ := hhd_poly C.w₂ 1 2 2 C.hw2_0 C.hw2_d0 C.hw2_dd0 C.hw2_sm
    have hev : (fun t => evalV3 c0 (C.γ 2 t 0) (C.γ 2 t 1) (C.γ 2 t 2)) =
        fun t => C.w₂ t * (1 - C.w₂ t) * (1 - 3 * (1 + t) + 2 * C.w₂ t) := by
      ext t; simp [γ, evalV3_c0_factor]
    rw [hev]
    have hd_all : ∀ t ∈ Metric.ball 0 C.r₀,
        HasDerivAt (fun s => C.w₂ s * (1 - C.w₂ s) * (1 - 3 * (1 + s) + 2 * C.w₂ s))
          ((deriv C.w₂ t * (1 - C.w₂ t) + C.w₂ t * (-deriv C.w₂ t)) * (1 - 3 * (1 + t) + 2 * C.w₂ t) +
            C.w₂ t * (1 - C.w₂ t) * (-3 + 2 * deriv C.w₂ t)) t := by
      intro t ht
      have hwt := ((C.hw2_sm.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht)).hasDerivAt
      have h1 := (hasDerivAt_const t (1 : ℂ)).sub hwt
      have h2 := ((hasDerivAt_const t (1 : ℂ)).sub
        (((hasDerivAt_id t).const_add 1).const_mul 3)).add (hwt.const_mul 2)
      exact ((hwt.mul h1).mul h2).congr_deriv (by simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, id_eq]; ring)
    have hd0 := hd_all 0 (Metric.mem_ball_self C.hr₀)
    have hd_eq : deriv (fun s => C.w₂ s * (1 - C.w₂ s) * (1 - 3 * (1 + s) + 2 * C.w₂ s)) =ᶠ[𝓝 0]
        fun t => (deriv C.w₂ t * (1 - C.w₂ t) + C.w₂ t * (-deriv C.w₂ t)) * (1 - 3 * (1 + t) + 2 * C.w₂ t) +
          C.w₂ t * (1 - C.w₂ t) * (-3 + 2 * deriv C.w₂ t) := by
      filter_upwards [Metric.ball_mem_nhds 0 C.hr₀] with t ht; exact (hd_all t ht).deriv
    have hdd0 : HasDerivAt (fun t => (deriv C.w₂ t * (1 - C.w₂ t) + C.w₂ t * (-deriv C.w₂ t)) *
        (1 - 3 * (1 + t) + 2 * C.w₂ t) + C.w₂ t * (1 - C.w₂ t) * (-3 + 2 * deriv C.w₂ t)) (-4) 0 := by
      have ha := (hw2''.mul ((hasDerivAt_const 0 (1 : ℂ)).sub hw2')).add (hw2'.mul hw2''.neg)
      have hb := ((hasDerivAt_const 0 (1 : ℂ)).sub
        (((hasDerivAt_id 0).const_add 1).const_mul 3)).add (hw2'.const_mul 2)
      have hc := (hw2'.mul ((hasDerivAt_const 0 (1 : ℂ)).sub hw2')).mul
        ((hasDerivAt_const 0 (-3 : ℂ)).add (hw2''.const_mul 2))
      exact ((ha.mul hb).add hc).congr_deriv (by simp [C.hw2_0, C.hw2_d0]; ring)
    exact ⟨by rw [evalV3_c0_factor]; simp [γ, C.hw2_0], by rw [hd0.deriv, C.hw2_0, C.hw2_d0]; ring,
      (hdd0.congr_of_eventuallyEq hd_eq).deriv⟩

/-- Exact derivatives of `mon3 k ∘ γ j` at `t = 0` match rows `1, 3, 5` of `MF0Int`! -/
lemma mon3_γ_deriv_zero (C : CanonicalCharts) (k : Fin 9) (j : Fin 3) :
    deriv (fun t => mon3 k.succ (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) 0 =
      (MF0Int (match j with | 0 => 1 | 1 => 3 | 2 => 5) k : ℂ) := by
  have hw0' : HasDerivAt C.w₀ 0 0 :=
    (((C.hw0_sm.differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self C.hr₀))).hasDerivAt).congr_deriv C.hw0_d0
  have hw1' : HasDerivAt C.w₁ 0 0 :=
    (((C.hw1_sm.differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self C.hr₀))).hasDerivAt).congr_deriv C.hw1_d0
  have hw2' : HasDerivAt C.w₂ 2 0 :=
    (((C.hw2_sm.differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self C.hr₀))).hasDerivAt).congr_deriv C.hw2_d0
  have hid : HasDerivAt (fun t : ℂ => t) 1 0 := hasDerivAt_id 0
  have h1p : HasDerivAt (fun t : ℂ => 1 + t) 1 0 := hid.const_add 1
  have hc1 : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 0 := hasDerivAt_const 0 1
  fin_cases j
  · fin_cases k <;> dsimp [mon3, γ, MF0Int]
    · exact (hid.mul (hw0'.pow 2)).deriv.trans (by simp [C.hw0_0])
    · exact ((hid.pow 2).mul hw0').deriv.trans (by simp [C.hw0_0])
    · exact (hid.pow 3).deriv.trans (by simp)
    · exact (hc1.mul (hw0'.pow 2)).deriv.trans (by simp [C.hw0_0])
    · exact ((hc1.mul hid).mul hw0').deriv.trans (by simp [C.hw0_0])
    · exact (hc1.mul (hid.pow 2)).deriv.trans (by simp)
    · exact ((hc1.pow 2).mul hw0').deriv.trans (by simp [C.hw0_0])
    · exact ((hc1.pow 2).mul hid).deriv.trans (by simp)
    · exact (hc1.pow 3).deriv.trans (by simp)
  · fin_cases k <;> dsimp [mon3, γ, MF0Int]
    · exact (hc1.mul (hid.pow 2)).deriv.trans (by simp)
    · exact ((hc1.pow 2).mul hid).deriv.trans (by simp)
    · exact (hc1.pow 3).deriv.trans (by simp)
    · exact (hw1'.mul (hid.pow 2)).deriv.trans (by simp [C.hw1_0])
    · exact ((hw1'.mul hc1).mul hid).deriv.trans (by simp [C.hw1_0])
    · exact (hw1'.mul (hc1.pow 2)).deriv.trans (by simp [C.hw1_0])
    · exact ((hw1'.pow 2).mul hid).deriv.trans (by simp [C.hw1_0])
    · exact ((hw1'.pow 2).mul hc1).deriv.trans (by simp [C.hw1_0])
    · exact (hw1'.pow 3).deriv.trans (by simp [C.hw1_0])
  · fin_cases k <;> dsimp [mon3, γ, MF0Int]
    · exact (h1p.mul (hw2'.pow 2)).deriv.trans (by simp [C.hw2_0]; norm_num)
    · exact ((h1p.pow 2).mul hw2').deriv.trans (by simp [C.hw2_0]; norm_num)
    · exact (h1p.pow 3).deriv.trans (by simp)
    · exact (hc1.mul (hw2'.pow 2)).deriv.trans (by simp [C.hw2_0]; norm_num)
    · exact ((hc1.mul h1p).mul hw2').deriv.trans (by simp [C.hw2_0]; norm_num)
    · exact (hc1.mul (h1p.pow 2)).deriv.trans (by simp)
    · exact ((hc1.pow 2).mul hw2').deriv.trans (by simp [C.hw2_0])
    · exact ((hc1.pow 2).mul h1p).deriv.trans (by simp)
    · exact (hc1.pow 3).deriv.trans (by simp)

end CanonicalCharts

/-- Helper to construct `CanonicalCharts` from `holo_implicit_branch` and `ajJacEquiv`. -/
private lemma hasFDerivAt_qf_x1' (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ => qfPoly 1 q.1 q.2)
      (qfDy 1 p.1 p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ +
       qfDz 1 p.1 p.2 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  unfold qfPoly qfDy qfDz
  simp only [one_pow, mul_one, one_mul]
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
  have hd := (((((((h2.sub (h1.pow 2)).sub
    ((hasFDerivAt_const (3 : ℂ) p).mul (h2.pow 2))).add
    (h1.pow 3)).add
    (((hasFDerivAt_const (2 : ℂ) p).mul h1).mul (h2.pow 2))).add
    (h2.pow 3)).add
    ((h1.pow 2).mul (h2.pow 2))).sub
    (((hasFDerivAt_const (3 : ℂ) p).mul h1).mul (h2.pow 3))).add
    (h2.pow 4)
  convert hd using 1
  ext
  · simp; ring
  · simp; ring

private lemma hasFDerivAt_qf_y1' (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ => qfPoly q.2 1 q.1)
      (qfDz p.2 1 p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
       qfDx p.2 1 p.1 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  unfold qfPoly qfDz qfDx
  simp only [one_pow, mul_one, one_mul]
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
  have hd := (((((((((h2.pow 3).mul h1).sub
    (h2.pow 2)).sub
    (((hasFDerivAt_const (3 : ℂ) p).mul (h2.pow 2)).mul (h1.pow 2))).add
    h2).add
    (((hasFDerivAt_const (2 : ℂ) p).mul h2).mul (h1.pow 2))).add
    (h2.mul (h1.pow 3))).add
    (h1.pow 2)).sub
    ((hasFDerivAt_const (3 : ℂ) p).mul (h1.pow 3))).add
    (h1.pow 4)
  convert hd using 1
  ext
  · simp; ring
  · simp; ring

private lemma hasDerivAt_qfDx_comp {f g h : ℂ → ℂ} {f' g' h' t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => qfDx (f s) (g s) (h s))
      ((6 * f t * h t - 2 * g t ^ 2 - 6 * h t ^ 2) * f' +
       (-4 * f t * g t + 3 * g t ^ 2 + 2 * h t ^ 2) * g' +
       (3 * f t ^ 2 - 12 * f t * h t + 4 * g t * h t + 3 * h t ^ 2) * h') t := by
  unfold qfDx
  exact ((((((hf.pow 2).const_mul 3).mul hh).sub ((hf.const_mul 2).mul (hg.pow 2))).sub
    ((hf.const_mul 6).mul (hh.pow 2))).add (hg.pow 3)).add
    ((hg.const_mul 2).mul (hh.pow 2)) |>.add (hh.pow 3) |>.congr_deriv (by simp only [Pi.pow_apply]; ring)

private lemma hasDerivAt_qfDy_comp {f g h : ℂ → ℂ} {f' g' h' t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => qfDy (f s) (g s) (h s))
      ((-4 * f t * g t + 3 * g t ^ 2 + 2 * h t ^ 2) * f' +
       (-2 * f t ^ 2 + 6 * f t * g t + 2 * h t ^ 2) * g' +
       (4 * f t * h t + 4 * g t * h t - 9 * h t ^ 2) * h') t := by
  unfold qfDy
  exact ((((((hf.pow 2).const_mul (-2)).mul hg).add ((hf.const_mul 3).mul (hg.pow 2))).add
    ((hf.const_mul 2).mul (hh.pow 2))).add ((hg.const_mul 2).mul (hh.pow 2))).sub
    ((hh.pow 3).const_mul 3) |>.congr_deriv (by simp only [Pi.pow_apply]; ring)

private lemma hasDerivAt_qfDz_comp {f g h : ℂ → ℂ} {f' g' h' t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => qfDz (f s) (g s) (h s))
      ((3 * f t ^ 2 - 12 * f t * h t + 4 * g t * h t + 3 * h t ^ 2) * f' +
       (4 * f t * h t + 4 * g t * h t - 9 * h t ^ 2) * g' +
       (-6 * f t ^ 2 + 4 * f t * g t + 6 * f t * h t + 2 * g t ^ 2 - 18 * g t * h t + 12 * h t ^ 2) * h') t := by
  unfold qfDz
  exact ((((((hf.pow 3).sub (((hf.pow 2).const_mul 6).mul hh)).add
    (((hf.const_mul 4).mul hg).mul hh)).add
    ((hf.const_mul 3).mul (hh.pow 2))).add
    (((hg.pow 2).const_mul 2).mul hh)).sub
    ((hg.const_mul 9).mul (hh.pow 2))).add
    ((hh.pow 3).const_mul 4) |>.congr_deriv (by simp only [Pi.pow_apply, Pi.mul_apply]; ring)

set_option maxHeartbeats 400000 in
/-- Existence of `CanonicalCharts` around `(P₀, P₁, P₄)`. -/
theorem exists_canonicalCharts : Nonempty CanonicalCharts := by
  have hQ_x1_sm : ContDiff ℂ (⊤ : ℕ∞) (fun q : ℂ × ℂ => qfPoly 1 q.1 q.2) :=
    contDiff_qfPoly_comp contDiff_const contDiff_fst contDiff_snd
  have hQ_y1_sm : ContDiff ℂ (⊤ : ℕ∞) (fun q : ℂ × ℂ => qfPoly q.2 1 q.1) :=
    contDiff_qfPoly_comp contDiff_snd contDiff_const contDiff_fst
  obtain ⟨rP0, _, w₀, hrP0, _, hw0_0, hw0_prop, _, hw0_sm, hw0_d⟩ :=
    holo_implicit_branch (fun q => qfPoly 1 q.1 q.2) (fun q => qfDy 1 q.1 q.2)
      (fun q => qfDz 1 q.1 q.2) 0 0 hQ_x1_sm hasFDerivAt_qf_x1'
      (by norm_num [qfPoly]) (by norm_num [qfDz])
  obtain ⟨rP1, _, w₁, hrP1, _, hw1_0, hw1_prop, _, hw1_sm, hw1_d⟩ :=
    holo_implicit_branch (fun q => qfPoly q.2 1 q.1) (fun q => qfDz q.2 1 q.1)
      (fun q => qfDx q.2 1 q.1) 0 0 hQ_y1_sm hasFDerivAt_qf_y1'
      (by norm_num [qfPoly]) (by norm_num [qfDx])
  obtain ⟨rP4, _, w₂raw, hrP4, _, hw2_0, hw2_prop, _, hw2_sm, hw2_d⟩ :=
    holo_implicit_branch (fun q => qfPoly 1 q.1 q.2) (fun q => qfDy 1 q.1 q.2)
      (fun q => qfDz 1 q.1 q.2) 1 1 hQ_x1_sm hasFDerivAt_qf_x1'
      (by norm_num [qfPoly]) (by norm_num [qfDz])
  let w₂ : ℂ → ℂ := fun t => w₂raw (1 + t)
  have hw2_0' : w₂ 0 = 1 := by simp [w₂, hw2_0]
  have hw2_sm' : ContDiffOn ℂ (⊤ : ℕ∞) w₂ (Metric.ball 0 rP4) :=
    hw2_sm.comp (contDiffOn_const.add contDiffOn_id) fun t ht => by
      rw [Metric.mem_ball] at ht ⊢; simpa [dist_eq_norm] using ht
  have hw2_d' : ∀ t ∈ Metric.ball 0 rP4, HasDerivAt w₂ (-(qfDy 1 (1 + t) (w₂ t)) / qfDz 1 (1 + t) (w₂ t)) t := by
    intro t ht
    have ht' : 1 + t ∈ Metric.ball 1 rP4 := by rw [Metric.mem_ball] at ht ⊢; simpa [dist_eq_norm] using ht
    have hshift : HasDerivAt (fun s : ℂ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    exact ((hw2_d (1 + t) ht').comp t hshift).congr_deriv (mul_one _)
  -- Compute exact 1st and 2nd derivatives of w₀, w₁, w₂ at 0!
  have hw0_d0 : deriv w₀ 0 = 0 := by
    rw [(hw0_d 0 (Metric.mem_ball_self hrP0)).deriv, hw0_0]; norm_num [qfDy, qfDz]
  have hw1_d0 : deriv w₁ 0 = 0 := by
    rw [(hw1_d 0 (Metric.mem_ball_self hrP1)).deriv, hw1_0]; norm_num [qfDz, qfDx]
  have hw2_d0 : deriv w₂ 0 = 2 := by
    rw [(hw2_d' 0 (Metric.mem_ball_self hrP4)).deriv, add_zero, hw2_0']; norm_num [qfDy, qfDz]
  have hw0_dd0 : deriv (deriv w₀) 0 = 2 := by
    have hev : deriv w₀ =ᶠ[𝓝 0] fun t => -(qfDy 1 t (w₀ t)) / qfDz 1 t (w₀ t) := by
      filter_upwards [Metric.ball_mem_nhds 0 hrP0] with t ht; exact (hw0_d t ht).deriv
    have hw0' : HasDerivAt w₀ 0 0 := (hw0_d 0 (Metric.mem_ball_self hrP0)).congr_deriv
      (by rw [hw0_0]; norm_num [qfDy, qfDz])
    have hnum : HasDerivAt (fun t => -(qfDy 1 t (w₀ t))) 2 0 :=
      (hasDerivAt_qfDy_comp (hasDerivAt_const 0 (1 : ℂ)) (hasDerivAt_id 0) hw0').neg.congr_deriv (by simp [hw0_0])
    have hden : HasDerivAt (fun t => qfDz 1 t (w₀ t)) 0 0 :=
      (hasDerivAt_qfDz_comp (hasDerivAt_const 0 (1 : ℂ)) (hasDerivAt_id 0) hw0').congr_deriv (by simp [hw0_0])
    have hdiv : HasDerivAt (fun t => -(qfDy 1 t (w₀ t)) / qfDz 1 t (w₀ t)) 2 0 :=
      (hnum.div hden (by rw [hw0_0]; norm_num [qfDz])).congr_deriv (by rw [hw0_0]; norm_num [qfDy, qfDz])
    exact (hdiv.congr_of_eventuallyEq hev).deriv
  have hw1_dd0 : deriv (deriv w₁) 0 = -2 := by
    have hev : deriv w₁ =ᶠ[𝓝 0] fun t => -(qfDz (w₁ t) 1 t) / qfDx (w₁ t) 1 t := by
      filter_upwards [Metric.ball_mem_nhds 0 hrP1] with t ht; exact (hw1_d t ht).deriv
    have hw1' : HasDerivAt w₁ 0 0 := (hw1_d 0 (Metric.mem_ball_self hrP1)).congr_deriv
      (by rw [hw1_0]; norm_num [qfDz, qfDx])
    have hnum : HasDerivAt (fun t => -(qfDz (w₁ t) 1 t)) (-2) 0 :=
      (hasDerivAt_qfDz_comp hw1' (hasDerivAt_const 0 (1 : ℂ)) (hasDerivAt_id 0)).neg.congr_deriv (by simp [hw1_0])
    have hden : HasDerivAt (fun t => qfDx (w₁ t) 1 t) 0 0 :=
      (hasDerivAt_qfDx_comp hw1' (hasDerivAt_const 0 (1 : ℂ)) (hasDerivAt_id 0)).congr_deriv (by simp [hw1_0])
    have hdiv : HasDerivAt (fun t => -(qfDz (w₁ t) 1 t) / qfDx (w₁ t) 1 t) (-2) 0 :=
      (hnum.div hden (by rw [hw1_0]; norm_num [qfDx])).congr_deriv (by rw [hw1_0]; norm_num [qfDz, qfDx])
    exact (hdiv.congr_of_eventuallyEq hev).deriv
  have hw2_dd0 : deriv (deriv w₂) 0 = 2 := by
    have hev : deriv w₂ =ᶠ[𝓝 0] fun t => -(qfDy 1 (1 + t) (w₂ t)) / qfDz 1 (1 + t) (w₂ t) := by
      filter_upwards [Metric.ball_mem_nhds 0 hrP4] with t ht; exact (hw2_d' t ht).deriv
    have hw2' : HasDerivAt w₂ 2 0 := (hw2_d' 0 (Metric.mem_ball_self hrP4)).congr_deriv
      (by rw [add_zero, hw2_0']; norm_num [qfDy, qfDz])
    have h1p : HasDerivAt (fun t : ℂ => 1 + t) 1 0 := (hasDerivAt_id 0).const_add 1
    have hnum : HasDerivAt (fun t => -(qfDy 1 (1 + t) (w₂ t))) (-4) 0 :=
      (hasDerivAt_qfDy_comp (hasDerivAt_const 0 (1 : ℂ)) h1p hw2').neg.congr_deriv (by simp [hw2_0']; norm_num)
    have hden : HasDerivAt (fun t => qfDz 1 (1 + t) (w₂ t)) (-1) 0 :=
      (hasDerivAt_qfDz_comp (hasDerivAt_const 0 (1 : ℂ)) h1p hw2').congr_deriv (by simp [hw2_0']; norm_num)
    have hdiv : HasDerivAt (fun t => -(qfDy 1 (1 + t) (w₂ t)) / qfDz 1 (1 + t) (w₂ t)) 2 0 :=
      (hnum.div hden (by rw [add_zero, hw2_0']; norm_num [qfDz])).congr_deriv (by rw [add_zero, hw2_0']; norm_num [qfDy, qfDz])
    exact (hdiv.congr_of_eventuallyEq hev).deriv
  -- Local injectivity & growth of y0(t) = t / w₀(t) via g0(t) := divDiff w₀ 0 t with g0'(0) = 1!
  let g0 : ℂ → ℂ := fun t => divDiff w₀ 0 t
  have hg0_strict : HasStrictDerivAt g0 1 0 := by
    have hpair := divDiff_hasStrictFDerivAt (p := ((0 : ℂ), (0 : ℂ))) hw0_sm (Metric.mem_ball_self hrP0) (Metric.mem_ball_self hrP0)
    have hline : HasStrictFDerivAt (fun t : ℂ => ((0 : ℂ), t))
        ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) 0 :=
      (hasStrictFDerivAt_const (0 : ℂ) 0).prodMk (hasStrictFDerivAt_id 0)
    have hcomp := (hpair.comp 0 hline).hasStrictDerivAt
    refine hcomp.congr_deriv ?_
    change divDiffFDeriv w₀ (0, 0) (0, 1) = 1
    simp only [divDiffFDeriv, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, zero_add,
      mul_one, sub_self, add_zero, hw0_dd0]
    have hi : ∫ s in (0 : ℝ)..1, (s : ℂ) * 2 = 1 := by
      have h1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) ((s : ℂ) * 2) s := by
        intro s _
        have h := (Complex.ofRealCLM.hasDerivAt (x := s)).pow 2
        exact h.congr_deriv (by simp [Complex.ofRealCLM_apply]; ring)
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
        ((Complex.continuous_ofReal.mul continuous_const).continuousOn.intervalIntegrable)
      simpa using h2
    exact hi
  have hg0_fstrict : HasStrictFDerivAt g0 (ContinuousLinearEquiv.refl ℂ ℂ : ℂ →L[ℂ] ℂ) 0 := by
    convert hg0_strict.hasStrictFDerivAt using 1; ext; simp
  let hg0_homeo := hg0_fstrict.toOpenPartialHomeomorph g0
  obtain ⟨rg0_inj, hrg0_inj, hrg0_sub⟩ := Metric.isOpen_iff.mp hg0_homeo.open_source 0
    hg0_fstrict.mem_toOpenPartialHomeomorph_source
  have hg0_0 : g0 0 = 0 := by simp [g0, divDiff_self, hw0_d0]
  have hg0_lim : Tendsto (fun t => g0 t / t) (𝓝[≠] 0) (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hg0_strict.hasDerivAt)
    simpa only [zero_add, hg0_0, sub_zero, smul_eq_mul, div_eq_inv_mul] using h
  have hg0_bd_nhds : { t : ℂ | t = 0 ∨ (‖g0 t‖ ≤ 2 * ‖t‖ ∧ (1 / 2) * ‖t‖ ≤ ‖g0 t‖) } ∈ 𝓝 0 := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖g0 t / t - 1‖ < 1 / 2 :=
      (hg0_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))).mono
        fun _ ht => by simpa [Metric.mem_ball, dist_eq_norm] using ht
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with t ht
    by_cases h0 : t = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hlt := ht h0
      have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr h0
      have hup : ‖g0 t / t‖ ≤ 3 / 2 := by
        have h := norm_add_le (g0 t / t - 1) 1; rw [sub_add_cancel, norm_one] at h; linarith
      have hlow : 1 / 2 ≤ ‖g0 t / t‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (1 - g0 t / t)
        rw [sub_sub_cancel, norm_one, norm_sub_rev] at h; linarith
      rw [norm_div] at hup hlow
      constructor
      · have := (div_le_iff₀ ht_pos).mp hup; linarith
      · have := (le_div_iff₀ ht_pos).mp hlow; linarith
  obtain ⟨rg0_bd, hrg0_bd, hrg0_bd_sub⟩ := Metric.mem_nhds_iff.mp hg0_bd_nhds
  -- Local injectivity & bounds for y2(t) = (1 + t) / w₂(t) with y2'(0) = -1!
  let y2 : ℂ → ℂ := fun t => (1 + t) / w₂ t
  have hy2_strict : HasStrictDerivAt y2 (-1) 0 := by
    have hcd : ContDiffAt ℂ ((0 : ℕ∞) + 1) y2 0 := by
      have hw2_at : ContDiffAt ℂ ((0 : ℕ∞) + 1) w₂ 0 :=
        (hw2_sm'.of_le (by norm_cast)).contDiffAt (Metric.ball_mem_nhds 0 hrP4)
      exact (contDiffAt_const.add contDiffAt_id).div hw2_at (by rw [hw2_0']; exact one_ne_zero)
    have hnum : HasDerivAt (fun t : ℂ => 1 + t) 1 0 := (hasDerivAt_id 0).const_add 1
    have hw2' : HasDerivAt w₂ 2 0 := (hw2_d' 0 (Metric.mem_ball_self hrP4)).congr_deriv
      (by rw [add_zero, hw2_0']; norm_num [qfDy, qfDz])
    have hd : HasDerivAt y2 (-1) 0 := (hnum.div hw2' (by rw [hw2_0']; exact one_ne_zero)).congr_deriv
      (by rw [hw2_0']; norm_num)
    exact hcd.hasStrictDerivAt hd (by simp)
  let negEquiv : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.equivOfInverse
    (-ContinuousLinearMap.id ℂ ℂ) (-ContinuousLinearMap.id ℂ ℂ) (fun x => by simp) (fun x => by simp)
  have hy2_fstrict : HasStrictFDerivAt y2 (negEquiv : ℂ →L[ℂ] ℂ) 0 := by
    convert hy2_strict.hasStrictFDerivAt using 1; ext; simp [negEquiv]
  let hy2_homeo := hy2_fstrict.toOpenPartialHomeomorph y2
  obtain ⟨ry2_inj, hry2_inj, hry2_sub⟩ := Metric.isOpen_iff.mp hy2_homeo.open_source 0
    hy2_fstrict.mem_toOpenPartialHomeomorph_source
  have hy2_cont : ContinuousAt y2 0 := hy2_strict.hasDerivAt.continuousAt
  have hy2_0 : y2 0 = 1 := by simp [y2, hw2_0']
  have hy2_nhds : { t : ℂ | ‖y2 t - 1‖ < 1 / 20 ∧ qfDiscY (y2 t) ≠ 0 } ∈ 𝓝 0 :=
    Filter.inter_mem
      (((hy2_cont.sub continuousAt_const).norm).preimage_mem_nhds
        (Iio_mem_nhds (show ‖y2 0 - 1‖ < 1 / 20 by rw [hy2_0, sub_self, norm_zero]; norm_num)))
      ((qfDiscY_continuous.continuousAt.comp hy2_cont).preimage_mem_nhds
        (isOpen_ne.mem_nhds (show qfDiscY (y2 0) ≠ 0 by rw [hy2_0]; exact qfDiscY_base_ne_zero.2.1)))
  obtain ⟨ry2_bd, hry2_bd, hry2_bd_sub⟩ := Metric.mem_nhds_iff.mp hy2_nhds
  -- Smallness & non-collinearity neighborhoods
  have hw0_cont : ContinuousAt w₀ 0 := hw0_sm.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hrP0)
  have hw1_cont : ContinuousAt w₁ 0 := hw1_sm.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hrP1)
  have hw2_cont : ContinuousAt w₂ 0 := hw2_sm'.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hrP4)
  obtain ⟨r0a, hr0a, h0a⟩ := Metric.mem_nhds_iff.mp ((hw0_cont.norm).preimage_mem_nhds
    (Iio_mem_nhds (show ‖w₀ 0‖ < 1 / 4 by rw [hw0_0, norm_zero]; norm_num)))
  obtain ⟨r1a, hr1a, h1a⟩ := Metric.mem_nhds_iff.mp ((hw1_cont.norm).preimage_mem_nhds
    (Iio_mem_nhds (show ‖w₁ 0‖ < 1 / 4 by rw [hw1_0, norm_zero]; norm_num)))
  obtain ⟨r2a, hr2a, h2a⟩ := Metric.mem_nhds_iff.mp (((hw2_cont.sub continuousAt_const).norm).preimage_mem_nhds
    (Iio_mem_nhds (show ‖w₂ 0 - 1‖ < 1 / 4 by rw [hw2_0', sub_self, norm_zero]; norm_num)))
  let γ : Fin 3 → ℂ → (Fin 3 → ℂ) := fun j t =>
    match j with | 0 => ![1, t, w₀ t] | 1 => ![w₁ t, 1, t] | 2 => ![1, 1 + t, w₂ t]
  have hdet_cont : ContinuousAt (fun t : Fin 3 → ℂ => (Matrix.of fun j i => γ j (t j) i).det) 0 := by
    have hcoord : ∀ j i : Fin 3, ContinuousAt (fun t : Fin 3 → ℂ => γ j (t j) i) 0 := by
      intro j i; fin_cases j <;> fin_cases i
      · exact continuousAt_const
      · exact continuousAt_apply 0 0
      · exact ContinuousAt.comp (g := w₀) (f := fun t : Fin 3 → ℂ => t 0) hw0_cont (continuousAt_apply 0 0)
      · exact ContinuousAt.comp (g := w₁) (f := fun t : Fin 3 → ℂ => t 1) hw1_cont (continuousAt_apply 1 0)
      · exact continuousAt_const
      · exact continuousAt_apply 1 0
      · exact continuousAt_const
      · exact continuousAt_const.add (continuousAt_apply 2 0)
      · exact ContinuousAt.comp (g := w₂) (f := fun t : Fin 3 → ℂ => t 2) hw2_cont (continuousAt_apply 2 0)
    have hmat : ContinuousAt (fun t : Fin 3 → ℂ => Matrix.of fun j i => γ j (t j) i) 0 :=
      continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun i => hcoord j i
    exact (Continuous.matrix_det (continuous_id : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => M))).continuousAt.comp hmat
  have hdet0 : (Matrix.of fun j i => γ j ((0 : Fin 3 → ℂ) j) i).det = 1 := by
    rw [Matrix.det_fin_three]; simp [γ, hw0_0, hw1_0, hw2_0']
  obtain ⟨rdet, hrdet, hrdet_sub⟩ := Metric.mem_nhds_iff.mp
    (hdet_cont.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [hdet0]; exact one_ne_zero)))
  -- Build ajLoc on a preliminary radius r1, get OpenPartialHomeomorph hAJ, then shrink r₀ inside hAJ.source!
  let r1 : ℝ := min (min (min rP0 rP1) (min rP4 rdet))
    (min (min (min rg0_inj rg0_bd) (min ry2_inj ry2_bd)) (min (min r0a r1a) (min r2a (1 / 200))))
  have hr1 : 0 < r1 := by dsimp [r1]; positivity
  have hr1_P0 : r1 ≤ rP0 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr1_P1 : r1 ≤ rP1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hr1_P4 : r1 ≤ rP4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr1_det : r1 ≤ rdet := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hr1_g0i : r1 ≤ rg0_inj := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hr1_g0b : r1 ≤ rg0_bd := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hr1_y2i : r1 ≤ ry2_inj := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hr1_y2b : r1 ≤ ry2_bd := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hr1_0a : r1 ≤ r0a := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hr1_1a : r1 ≤ r1a := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hr1_2a : r1 ≤ r2a := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hr1_200 : r1 ≤ 1 / 200 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  let omegaPull : Fin 3 → Fin 3 → ℂ → ℂ := fun j i t =>
    match j with
    | 0 => (![1, t, w₀ t] : Fin 3 → ℂ) i / qfDz 1 t (w₀ t)
    | 1 => (![w₁ t, 1, t] : Fin 3 → ℂ) i / qfDx (w₁ t) 1 t
    | 2 => (![1, 1 + t, w₂ t] : Fin 3 → ℂ) i / qfDz 1 (1 + t) (w₂ t)
  have homega_sm : ∀ (j i : Fin 3), ContDiffOn ℂ 1 (omegaPull j i) (Metric.ball 0 r1) := by
    intro j i
    have hw0_1 : ContDiffOn ℂ 1 w₀ (Metric.ball 0 r1) := (hw0_sm.mono (Metric.ball_subset_ball hr1_P0)).of_le (by simp)
    have hw1_1 : ContDiffOn ℂ 1 w₁ (Metric.ball 0 r1) := (hw1_sm.mono (Metric.ball_subset_ball hr1_P1)).of_le (by simp)
    have hw2_1 : ContDiffOn ℂ 1 w₂ (Metric.ball 0 r1) := (hw2_sm'.mono (Metric.ball_subset_ball hr1_P4)).of_le (by simp)
    fin_cases j
    · refine ContDiffOn.div ?_ (contDiffOn_qfDz_comp contDiffOn_const contDiffOn_id hw0_1)
        (fun t ht => (hw0_prop t (Metric.ball_subset_ball hr1_P0 ht)).2.2)
      fin_cases i <;> [exact contDiffOn_const; exact contDiffOn_id; exact hw0_1]
    · refine ContDiffOn.div ?_ (contDiffOn_qfDx_comp hw1_1 contDiffOn_const contDiffOn_id)
        (fun t ht => (hw1_prop t (Metric.ball_subset_ball hr1_P1 ht)).2.2)
      fin_cases i <;> [exact hw1_1; exact contDiffOn_const; exact contDiffOn_id]
    · refine ContDiffOn.div ?_ (contDiffOn_qfDz_comp contDiffOn_const (contDiffOn_const.add contDiffOn_id) hw2_1)
        (fun t ht => (hw2_prop (1 + t) (by rw [Metric.mem_ball] at ht ⊢; simpa [dist_eq_norm] using lt_of_lt_of_le ht hr1_P4)).2.2)
      fin_cases i <;> [exact contDiffOn_const; exact contDiffOn_const.add contDiffOn_id; exact hw2_1]
  let ajLoc : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun t i => ∑ j : Fin 3, holoInt (omegaPull j i) (t j)
  have homega0 : ∀ j i : Fin 3, omegaPull j i 0 =
      match j, i with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => -1 := by
    intro j i
    fin_cases j <;> fin_cases i <;> simp [omegaPull, hw0_0, hw1_0, hw2_0', qfDx, qfDz] <;> norm_num
  have haj_strict : HasStrictFDerivAt ajLoc (ajJacEquiv : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) 0 := by
    have hpi : (ajJacEquiv : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) =
        ContinuousLinearMap.pi
          (fun i => ∑ j : Fin 3, omegaPull j i 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j) := by
      ext v i; fin_cases i <;> simp [ajJacEquiv, Fin.sum_univ_three, homega0] <;> ring
    rw [hpi, hasStrictFDerivAt_pi]
    intro i
    refine HasStrictFDerivAt.sum (𝕜 := ℂ) (u := Finset.univ)
      (A := fun j (t : Fin 3 → ℂ) => holoInt (omegaPull j i) (t j))
      (A' := fun j => omegaPull j i 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j) fun j _ => ?_
    have hd := (holoInt_hasStrictDerivAt (homega_sm j i) (Metric.mem_ball_self hr1)).hasStrictFDerivAt
    have hproj : HasStrictFDerivAt (fun t : Fin 3 → ℂ => t j)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).hasStrictFDerivAt
    have hcomp := HasStrictFDerivAt.comp (f := fun t : Fin 3 → ℂ => t j)
      (g := holoInt (omegaPull j i)) (0 : Fin 3 → ℂ) hd hproj
    have heq : (ContinuousLinearMap.toSpanSingleton ℂ (omegaPull j i 0)).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j) =
        omegaPull j i 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j := by
      ext v; simp [mul_comm]
    rwa [heq] at hcomp
  let hAJ := haj_strict.toOpenPartialHomeomorph ajLoc
  have h0_src : (0 : Fin 3 → ℂ) ∈ hAJ.source := haj_strict.mem_toOpenPartialHomeomorph_source
  have haj0 : ajLoc 0 = 0 := by ext i; simp [ajLoc, holoInt_zero]
  have h0_tgt : (0 : Fin 3 → ℂ) ∈ hAJ.target := haj0 ▸ hAJ.map_source h0_src
  obtain ⟨rsrc, hrsrc, hrsrc_sub⟩ := Metric.isOpen_iff.mp hAJ.open_source 0 h0_src
  let r₀ : ℝ := min r1 rsrc
  have hr₀ : 0 < r₀ := lt_min hr1 hrsrc
  have hr0_r1 : r₀ ≤ r1 := min_le_left _ _
  have hr0_src : r₀ ≤ rsrc := min_le_right _ _
  have hinv_cont : ContinuousAt hAJ.symm 0 :=
    hAJ.continuousOn_invFun.continuousAt (hAJ.open_target.mem_nhds h0_tgt)
  have hinv0 : hAJ.symm 0 = 0 := by
    have := hAJ.left_inv h0_src
    change hAJ.symm (ajLoc 0) = 0 at this
    rwa [haj0] at this
  have hnhds_inv : hAJ.target ∩ hAJ.symm ⁻¹' Metric.ball (0 : Fin 3 → ℂ) r₀ ∈ 𝓝 (0 : Fin 3 → ℂ) :=
    Filter.inter_mem (hAJ.open_target.mem_nhds h0_tgt)
      (hinv_cont.preimage_mem_nhds (by rw [hinv0]; exact Metric.ball_mem_nhds 0 hr₀))
  obtain ⟨ε₀, hε₀, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds_inv
  refine ⟨⟨r₀, hr₀, le_trans hr0_r1 hr1_200, w₀, w₁, w₂, hw0_0, hw1_0, hw2_0',
    hw0_d0, hw1_d0, hw2_d0, hw0_dd0, hw1_dd0, hw2_dd0,
    hw0_sm.mono (Metric.ball_subset_ball (le_trans hr0_r1 hr1_P0)),
    hw1_sm.mono (Metric.ball_subset_ball (le_trans hr0_r1 hr1_P1)),
    hw2_sm'.mono (Metric.ball_subset_ball (le_trans hr0_r1 hr1_P4)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ε₀, hε₀, hAJ.symm, hinv0, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    have ht' := Metric.ball_subset_ball (le_trans hr0_r1 hr1_P0) ht
    exact ⟨(hw0_prop t ht').1, (hw0_prop t ht').2.2, hw0_d t ht'⟩
  · intro t ht
    have ht' := Metric.ball_subset_ball (le_trans hr0_r1 hr1_P1) ht
    exact ⟨(hw1_prop t ht').1, (hw1_prop t ht').2.2, hw1_d t ht'⟩
  · intro t ht
    have ht' := Metric.ball_subset_ball (le_trans hr0_r1 hr1_P4) ht
    have ht1 : 1 + t ∈ Metric.ball 1 rP4 := by rw [Metric.mem_ball] at ht' ⊢; simpa [dist_eq_norm] using ht'
    exact ⟨(hw2_prop (1 + t) ht1).1, (hw2_prop (1 + t) ht1).2.2, hw2_d' t ht'⟩
  · intro t ht ht0
    have hmul : t * g0 t = w₀ t := by
      have h := divDiff_mul_sub hw0_sm (Metric.mem_ball_self hrP0)
        (Metric.ball_subset_ball (le_trans hr0_r1 hr1_P0) ht)
      simpa [g0, hw0_0] using h
    have hbd := hrg0_bd_sub (Metric.ball_subset_ball (le_trans hr0_r1 hr1_g0b) ht)
    rcases hbd with h | ⟨hup, hlow⟩
    · exact absurd h ht0
    · have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
      have ht_le : ‖t‖ < 1 / 200 := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using ht) (le_trans hr0_r1 hr1_200)
      have hg0_ne : g0 t ≠ 0 := norm_pos_iff.mp (by linarith)
      have hw_ne : w₀ t ≠ 0 := by rw [← hmul]; exact mul_ne_zero ht0 hg0_ne
      refine ⟨hw_ne, ?_⟩
      have hdiv : t / w₀ t = (g0 t)⁻¹ := by rw [← hmul]; field_simp [ht0, hg0_ne]
      rw [hdiv, norm_inv]
      have hgt : ‖g0 t‖ ≤ 1 / 100 := by linarith
      exact (le_inv_comm₀ (by norm_num : (0 : ℝ) < 100) (norm_pos_iff.mpr hg0_ne)).mpr
        (by rwa [← one_div])
  · intro t ht
    have h2 : ‖w₂ t - 1‖ < 1 / 4 := h2a (Metric.ball_subset_ball (le_trans hr0_r1 hr1_2a) ht)
    have hw_ne : w₂ t ≠ 0 := fun h0 => by rw [h0, zero_sub, norm_neg, norm_one] at h2; linarith
    have hy := hry2_bd_sub (Metric.ball_subset_ball (le_trans hr0_r1 hr1_y2b) ht)
    exact ⟨hw_ne, hy.1, hy.2⟩
  · intro t₁ ht₁ t₂ ht₂ ht1 ht2 heq
    have hm1 : t₁ * g0 t₁ = w₀ t₁ := by
      simpa [g0, hw0_0] using divDiff_mul_sub hw0_sm (Metric.mem_ball_self hrP0)
        (Metric.ball_subset_ball (le_trans hr0_r1 hr1_P0) ht₁)
    have hm2 : t₂ * g0 t₂ = w₀ t₂ := by
      simpa [g0, hw0_0] using divDiff_mul_sub hw0_sm (Metric.mem_ball_self hrP0)
        (Metric.ball_subset_ball (le_trans hr0_r1 hr1_P0) ht₂)
    have hbd1 := (hrg0_bd_sub (Metric.ball_subset_ball (le_trans hr0_r1 hr1_g0b) ht₁)).resolve_left ht1
    have hbd2 := (hrg0_bd_sub (Metric.ball_subset_ball (le_trans hr0_r1 hr1_g0b) ht₂)).resolve_left ht2
    have hg1 : g0 t₁ ≠ 0 := norm_pos_iff.mp (by linarith [norm_pos_iff.mpr ht1])
    have hg2 : g0 t₂ ≠ 0 := norm_pos_iff.mp (by linarith [norm_pos_iff.mpr ht2])
    have hinv_eq : (g0 t₁)⁻¹ = (g0 t₂)⁻¹ := by
      have h1 : t₁ / w₀ t₁ = (g0 t₁)⁻¹ := by rw [← hm1]; field_simp [ht1, hg1]
      have h2 : t₂ / w₀ t₂ = (g0 t₂)⁻¹ := by rw [← hm2]; field_simp [ht2, hg2]
      rwa [← h1, ← h2]
    have hg_eq : g0 t₁ = g0 t₂ := inv_injective hinv_eq
    exact hg0_homeo.injOn (hrg0_sub (Metric.ball_subset_ball (le_trans hr0_r1 hr1_g0i) ht₁))
      (hrg0_sub (Metric.ball_subset_ball (le_trans hr0_r1 hr1_g0i) ht₂)) hg_eq
  · intro t₁ ht₁ t₂ ht₂ heq
    exact hy2_homeo.injOn (hry2_sub (Metric.ball_subset_ball (le_trans hr0_r1 hr1_y2i) ht₁))
      (hry2_sub (Metric.ball_subset_ball (le_trans hr0_r1 hr1_y2i) ht₂)) heq
  · intro t ht; exact h0a (Metric.ball_subset_ball (le_trans hr0_r1 hr1_0a) ht)
  · intro t ht; exact h1a (Metric.ball_subset_ball (le_trans hr0_r1 hr1_1a) ht)
  · intro t ht; exact h2a (Metric.ball_subset_ball (le_trans hr0_r1 hr1_2a) ht)
  · intro t ht
    have hmat_eq : (Matrix.of ![![1, t 0, w₀ (t 0)], ![w₁ (t 1), 1, t 1], ![1, 1 + t 2, w₂ (t 2)] ]) =
        Matrix.of (fun j i => γ j (t j) i) := by
      ext j i; fin_cases j <;> fin_cases i <;> rfl
    change (Matrix.of ![![1, t 0, w₀ (t 0)], ![w₁ (t 1), 1, t 1], ![1, 1 + t 2, w₂ (t 2)] ]).det ≠ 0
    rw [hmat_eq]
    refine hrdet_sub ?_
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hrdet]
    intro j
    exact lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using ht j) (le_trans hr0_r1 hr1_det)
  · intro v hv j
    have hb : hAJ.symm v ∈ Metric.ball (0 : Fin 3 → ℂ) r₀ := (hε_sub hv).2
    rw [Metric.mem_ball, dist_zero_right] at hb ⊢
    exact lt_of_le_of_lt (norm_le_pi_norm (hAJ.symm v) j) hb
  · exact hAJ.continuousOn_invFun.mono fun v hv => (hε_sub hv).1
  · intro v hv
    have hrew : (fun i => ∑ j : Fin 3, holoInt (match j with
        | 0 => fun t => (![1, t, w₀ t] : Fin 3 → ℂ) i / qfDz 1 t (w₀ t)
        | 1 => fun t => (![w₁ t, 1, t] : Fin 3 → ℂ) i / qfDx (w₁ t) 1 t
        | 2 => fun t => (![1, 1 + t, w₂ t] : Fin 3 → ℂ) i / qfDz 1 (1 + t) (w₂ t)) (hAJ.symm v j)) =
        ajLoc (hAJ.symm v) := by
      ext i; refine Finset.sum_congr rfl fun j _ => ?_; fin_cases j <;> rfl
    rw [hrew]; exact hAJ.right_inv (hε_sub hv).1
  · intro t ht _
    have hrew : (fun i => ∑ j : Fin 3, holoInt (match j with
        | 0 => fun s => (![1, s, w₀ s] : Fin 3 → ℂ) i / qfDz 1 s (w₀ s)
        | 1 => fun s => (![w₁ s, 1, s] : Fin 3 → ℂ) i / qfDx (w₁ s) 1 s
        | 2 => fun s => (![1, 1 + s, w₂ s] : Fin 3 → ℂ) i / qfDz 1 (1 + s) (w₂ s)) (t j)) =
        ajLoc t := by
      ext i; refine Finset.sum_congr rfl fun j _ => ?_; fin_cases j <;> rfl
    rw [hrew]
    have hmem : t ∈ hAJ.source := hrsrc_sub (by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hrsrc]
      intro j
      exact lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using ht j) hr0_src)
    exact hAJ.left_inv hmem

end BdmtvSplitCartan13.Stage3
