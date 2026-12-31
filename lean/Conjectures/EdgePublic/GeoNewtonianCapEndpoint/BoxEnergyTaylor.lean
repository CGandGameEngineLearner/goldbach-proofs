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

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergyTaylor

/-! ### Section 4: Second-Order Exponential Matrix Taylor Bound for `H_box` (No `L` Growth) -/

private lemma norm_exp_clm_le {d : ℕ} (A : Ed d →L[ℝ] Ed d) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have : CompleteSpace (Ed d →L[ℝ] Ed d) := FiniteDimensional.completeSpace ℝ _
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hsum_rhs : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * ‖A‖ ^ n) := by
    simpa [smul_eq_mul] using NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖A‖
  refine le_trans (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A))
    (Summable.tsum_le_tsum (fun n => ?_) (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A) hsum_rhs)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  cases n with
  | zero =>
    rw [pow_zero, pow_zero]
    change ‖ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  | succ k => exact norm_pow_le' A (Nat.succ_pos k)

private lemma exp_add_smul {d : ℕ} (M : Ed d →L[ℝ] Ed d) (u v : ℝ) :
    NormedSpace.exp ((u + v) • M) = NormedSpace.exp (u • M) * NormedSpace.exp (v • M) := by
  have : CompleteSpace (Ed d →L[ℝ] Ed d) := FiniteDimensional.completeSpace ℝ _
  rw [add_smul u v M]
  have hcomm : Commute (u • M) (v • M) := by
    change (u • M) * (v • M) = (v • M) * (u • M)
    refine ContinuousLinearMap.ext fun x => ?_
    change u • M (v • M x) = v • M (u • M x)
    rw [map_smul, map_smul, smul_comm u v]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
    ((NormedSpace.expSeries_radius_eq_top ℝ (Ed d →L[ℝ] Ed d)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (Ed d →L[ℝ] Ed d)).symm ▸ edist_lt_top _ _)

private lemma hasDerivAt_exp_apply {d : ℕ} (M : Ed d →L[ℝ] Ed d) (z : Ed d) (u : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • M) z) (M (NormedSpace.exp (u • M) z)) u := by
  have : CompleteSpace (Ed d →L[ℝ] Ed d) := FiniteDimensional.completeSpace ℝ _
  let ev : (Ed d →L[ℝ] Ed d) →L[ℝ] Ed d := ContinuousLinearMap.apply ℝ (Ed d) z
  have h := ev.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const' M u)
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv rfl

/-- Elementary 1D second-order Taylor remainder bound via MVT twice. -/
private lemma real_taylor2_bound {f f' f'' : ℝ → ℝ} {a M2 : ℝ} (ha : 0 < a) (hM2 : 0 ≤ M2)
    (hf : ∀ u ∈ Icc (-a) a, HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Icc (-a) a, HasDerivAt f' (f'' u) u)
    (hbd : ∀ u ∈ Icc (-a) a, |f'' u| ≤ M2)
    {t : ℝ} (ht : |t| ≤ a) :
    |f t - f 0 - t * f' 0| ≤ M2 * t ^ 2 := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  have ht_mem : t ∈ Icc (-a) a := abs_le.mp ht
  let g : ℝ → ℝ := fun u => f u - f 0 - u * f' 0
  let g' : ℝ → ℝ := fun u => f' u - f' 0
  have hg : ∀ u ∈ Icc (-a) a, HasDerivAt g (g' u) u := fun u hu => by
    have h1 := ((hf u hu).sub_const (f 0)).fun_sub ((hasDerivAt_id u).mul_const (f' 0))
    simpa [g, g'] using h1
  have hstep : ∀ {x y : ℝ}, x < y → Icc x y ⊆ Icc (-a) a →
      (∃ c ∈ Ioo x y, g y - g x = (y - x) * g' c) ∧
      (∃ c' ∈ Ioo x y, f' y - f' x = (y - x) * f'' c') := fun {x y} hxy hsub => by
    have hg_cont : ContinuousOn g (Icc x y) := fun u hu => (hg u (hsub hu)).continuousAt.continuousWithinAt
    have hf'_cont : ContinuousOn f' (Icc x y) := fun u hu => (hf' u (hsub hu)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_slope g g' hxy hg_cont (fun u hu => hg u (hsub (Ioo_subset_Icc_self hu)))
    obtain ⟨c', hc', hfc⟩ := exists_hasDerivAt_eq_slope f' f'' hxy hf'_cont (fun u hu => hf' u (hsub (Ioo_subset_Icc_self hu)))
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    exact ⟨⟨c, hc, by field_simp [hne] at hgc; linarith⟩, ⟨c', hc', by field_simp [hne] at hfc; linarith⟩⟩
  have hbd_f' : ∀ c ∈ Icc (-a) a, |f' c - f' 0| ≤ M2 * |c| := fun c hc => by
    by_cases hc0 : c = 0
    · subst hc0; simp
    rcases lt_or_gt_of_ne hc0 with hlt | hgt
    · obtain ⟨_, c', hc', hEq⟩ := hstep hlt (fun u hu => ⟨le_trans hc.1 hu.1, le_trans hu.2 ha.le⟩)
      have hc'm : c' ∈ Icc (-a) a := ⟨le_trans hc.1 hc'.1.le, le_trans hc'.2.le ha.le⟩
      have habs : |f' c - f' 0| = |c| * |f'' c'| := by
        rw [show f' c - f' 0 = -(f' 0 - f' c) by ring, abs_neg, hEq, zero_sub, abs_mul, abs_neg]
      rw [habs, mul_comm]; exact mul_le_mul_of_nonneg_right (hbd c' hc'm) (abs_nonneg c)
    · obtain ⟨_, c', hc', hEq⟩ := hstep hgt (fun u hu => ⟨le_trans (neg_nonpos.mpr ha.le) hu.1, le_trans hu.2 hc.2⟩)
      have hc'm : c' ∈ Icc (-a) a := ⟨le_trans (neg_nonpos.mpr ha.le) hc'.1.le, le_trans hc'.2.le hc.2⟩
      have habs : |f' c - f' 0| = |c| * |f'' c'| := by rw [hEq, sub_zero, abs_mul]
      rw [habs, mul_comm]; exact mul_le_mul_of_nonneg_right (hbd c' hc'm) (abs_nonneg c)
  rcases lt_or_gt_of_ne ht0 with hlt | hgt
  · obtain ⟨⟨c, hc, hEq⟩, _⟩ := hstep hlt (fun u hu => ⟨le_trans ht_mem.1 hu.1, le_trans hu.2 ha.le⟩)
    have hcm : c ∈ Icc (-a) a := ⟨le_trans ht_mem.1 hc.1.le, le_trans hc.2.le ha.le⟩
    have hc_abs : |c| ≤ |t| := by rw [abs_of_neg hc.2, abs_of_neg hlt]; linarith [hc.1]
    have hg0 : g 0 = 0 := by simp [g]
    have hgt_eq : |g t| = |t| * |f' c - f' 0| := by
      rw [show g t = -(g 0 - g t) by linarith, abs_neg, hEq, zero_sub, abs_mul, abs_neg]
    change |g t| ≤ _
    calc |g t| = |t| * |f' c - f' 0| := hgt_eq
      _ ≤ |t| * (M2 * |c|) := mul_le_mul_of_nonneg_left (hbd_f' c hcm) (abs_nonneg t)
      _ ≤ |t| * (M2 * |t|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_abs hM2) (abs_nonneg t)
      _ = M2 * t ^ 2 := by rw [← mul_assoc, mul_comm |t| M2, mul_assoc, ← sq, sq_abs]
  · obtain ⟨⟨c, hc, hEq⟩, _⟩ := hstep hgt (fun u hu => ⟨le_trans (neg_nonpos.mpr ha.le) hu.1, le_trans hu.2 ht_mem.2⟩)
    have hcm : c ∈ Icc (-a) a := ⟨le_trans (neg_nonpos.mpr ha.le) hc.1.le, le_trans hc.2.le ht_mem.2⟩
    have hc_abs : |c| ≤ |t| := by rw [abs_of_pos hc.1, abs_of_pos hgt]; linarith [hc.2]
    have hg0 : g 0 = 0 := by simp [g]
    have hgt_eq : |g t| = |t| * |f' c - f' 0| := by
      rw [show g t = g t - g 0 by linarith, hEq, sub_zero, abs_mul]
    change |g t| ≤ _
    calc |g t| = |t| * |f' c - f' 0| := hgt_eq
      _ ≤ |t| * (M2 * |c|) := mul_le_mul_of_nonneg_left (hbd_f' c hcm) (abs_nonneg t)
      _ ≤ |t| * (M2 * |t|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_abs hM2) (abs_nonneg t)
      _ = M2 * t ^ 2 := by rw [← mul_assoc, mul_comm |t| M2, mul_assoc, ← sq, sq_abs]

private lemma prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs hga

/-- Derivative of `u ↦ iteratedFDeriv ℝ n f (p u) (fun i => q i u)` along smooth curves `p, q`. -/
private lemma hasDerivAt_iteratedFDeriv_eval {d n : ℕ} {f : Ed d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {p : ℝ → Ed d} {p' : Ed d} {q : Fin n → ℝ → Ed d} {q' : Fin n → Ed d} {u : ℝ}
    (hp : HasDerivAt p p' u) (hq : ∀ i : Fin n, HasDerivAt (q i) (q' i) u) :
    HasDerivAt (fun s => iteratedFDeriv ℝ n f (p s) (fun i => q i s))
      (iteratedFDeriv ℝ (n + 1) f (p u) (Fin.cons p' (fun i => q i u)) +
        ∑ r : Fin n, iteratedFDeriv ℝ n f (p u) (Function.update (fun i => q i u) r (q' r))) u := by
  have hdn : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) (p u) :=
    (hf.iteratedFDeriv_right (m := (1 : ℕ)) (by simp)).differentiable (by simp) (p u)
  have hcomp := hdn.hasFDerivAt.comp u hp.hasFDerivAt
  have hmul := hcomp.continuousMultilinearMap_apply (fun i => (hq i).hasFDerivAt)
  refine hmul.hasDerivAt.congr_deriv ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply, Function.comp_apply,
    ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  refine congrArg (· + _) ?_
  have h1 := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := n) (f := f) (x := p u)
    (m := (Fin.cons p' (fun i => q i u) : Fin (n + 1) → Ed d))
  simpa [Fin.cons_zero, Fin.tail_cons] using h1.symm

/-- Exact Leibniz-chain formula for `D^k (w ↦ Df(w)[M w])` for `C^∞` scalar `f` and CLM `M`. -/
private lemma iteratedFDeriv_fderiv_apply_clm {d : ℕ} {f : Ed d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (M : Ed d →L[ℝ] Ed d) (k : ℕ) :
    ∀ (v : Ed d) (m : Fin k → Ed d),
      iteratedFDeriv ℝ k (fun w => fderiv ℝ f w (M w)) v m =
        iteratedFDeriv ℝ (k + 1) f v (Fin.cons (M v) m) +
        ∑ r : Fin k, iteratedFDeriv ℝ k f v (Function.update m r (M (m r))) := by
  have h1_apply : ∀ (n : ℕ) (z d0 : Ed d) (u : Fin n → Ed d),
      fderiv ℝ (iteratedFDeriv ℝ n f) z d0 u = iteratedFDeriv ℝ (n + 1) f z (Fin.cons d0 u) := fun n z d0 u => by
    have h := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := n) (f := f) (x := z)
      (m := (Fin.cons d0 u : Fin (n + 1) → Ed d))
    simpa [Fin.cons_zero, Fin.tail_cons] using h.symm
  have hF_u_fderiv : ∀ (n : ℕ) (u : Fin n → Ed d) (z : Ed d),
      HasFDerivAt (fun w => iteratedFDeriv ℝ n f w u)
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Ed d) ℝ u).comp
          (fderiv ℝ (iteratedFDeriv ℝ n f) z)) z := fun n u z => by
    have hdn : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) z :=
      (hf.iteratedFDeriv_right (m := (1 : ℕ)) (by simp)).differentiable (by simp) z
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Ed d) ℝ u).hasFDerivAt.comp z hdn.hasFDerivAt
  have hF_u_cd : ∀ (n : ℕ) (u : Fin n → Ed d), ContDiff ℝ (⊤ : ℕ∞) (fun w => iteratedFDeriv ℝ n f w u) := fun n u =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Ed d) ℝ u).contDiff.comp
      (hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp))
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w => fderiv ℝ f w (M w)) :=
    (hf.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).clm_apply M.contDiff
  induction k with
  | zero =>
    intro v m
    simp only [iteratedFDeriv_zero_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact (iteratedFDeriv_one_apply (f := f) (x := v) (m := Fin.cons (M v) m)).symm
  | succ k ih =>
    intro v m
    let u : Fin k → Ed d := Fin.tail m
    have hm_cons : (Fin.cons (m 0) u : Fin (k + 1) → Ed d) = m := Fin.cons_self_tail m
    have hsucc : iteratedFDeriv ℝ (k + 1) (fun w => fderiv ℝ f w (M w)) v m =
        fderiv ℝ (iteratedFDeriv ℝ k (fun w => fderiv ℝ f w (M w))) v (m 0) u := by
      have h := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := k) (f := fun w => fderiv ℝ f w (M w)) (x := v) (m := m)
      simpa [u] using h
    rw [hsucc]
    have hdk : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun w => fderiv ℝ f w (M w))) v :=
      (hg_cd.iteratedFDeriv_right (m := (1 : ℕ)) (by simp)).differentiable (by simp) v
    let ev_u := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Ed d) ℝ u
    have hLHS : HasFDerivAt (fun w => iteratedFDeriv ℝ k (fun z => fderiv ℝ f z (M z)) w u)
        (ev_u.comp (fderiv ℝ (iteratedFDeriv ℝ k (fun z => fderiv ℝ f z (M z))) v)) v :=
      ev_u.hasFDerivAt.comp v hdk.hasFDerivAt
    -- Rewrite the scalar function using `ih`
    let F_u : Ed d → ℝ := fun w => iteratedFDeriv ℝ k f w u
    have hF_u_fd : ∀ w h : Ed d, fderiv ℝ F_u w h = iteratedFDeriv ℝ (k + 1) f w (Fin.cons h u) := fun w h => by
      rw [(hF_u_fderiv k u w).fderiv]
      simp [h1_apply k w h u]
    have hfun_eq : (fun w => iteratedFDeriv ℝ k (fun z => fderiv ℝ f z (M z)) w u) =
        fun w => fderiv ℝ F_u w (M w) + ∑ r : Fin k, iteratedFDeriv ℝ k f w (Function.update u r (M (u r))) := by
      funext w; rw [ih w u, hF_u_fd w (M w)]
    have hF_u_cd2 : ContDiff ℝ (⊤ : ℕ∞) F_u := hF_u_cd k u
    have hdF : DifferentiableAt ℝ (fderiv ℝ F_u) v :=
      (hF_u_cd2.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).differentiable (by simp) v
    have hterm1 : HasFDerivAt (fun w => fderiv ℝ F_u w (M w))
        ((fderiv ℝ F_u v).comp M + (ContinuousLinearMap.apply ℝ ℝ (M v)).comp (fderiv ℝ (fderiv ℝ F_u) v)) v := by
      have h := hdF.hasFDerivAt.clm_apply M.hasFDerivAt
      refine h.congr_fderiv ?_
      ext h0; simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.flip_apply]
    have hterm2 : HasFDerivAt (fun w => ∑ r : Fin k, iteratedFDeriv ℝ k f w (Function.update u r (M (u r))))
        (∑ r : Fin k, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Ed d) ℝ
          (Function.update u r (M (u r)))).comp (fderiv ℝ (iteratedFDeriv ℝ k f) v)) v :=
      HasFDerivAt.fun_sum fun r _ => hF_u_fderiv k (Function.update u r (M (u r))) v
    have hRHS : HasFDerivAt (fun w => iteratedFDeriv ℝ k (fun z => fderiv ℝ f z (M z)) w u)
        (((fderiv ℝ F_u v).comp M + (ContinuousLinearMap.apply ℝ ℝ (M v)).comp (fderiv ℝ (fderiv ℝ F_u) v)) +
          ∑ r : Fin k, (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Ed d) ℝ
            (Function.update u r (M (u r)))).comp (fderiv ℝ (iteratedFDeriv ℝ k f) v)) v := by
      rw [hfun_eq]; exact hterm1.add hterm2
    have hEq_fd := hLHS.unique hRHS
    have hval := congrArg (fun L : Ed d →L[ℝ] ℝ => L (m 0)) hEq_fd
    simp only [ev_u, add_apply, ContinuousLinearMap.comp_apply, sum_apply,
      ContinuousMultilinearMap.apply_apply, ContinuousLinearMap.apply_apply] at hval
    -- Symmetry of `fderiv ℝ (fderiv ℝ F_u) v`: swap `(m 0)` and `(M v)`!
    have hsymm : fderiv ℝ (fderiv ℝ F_u) v (m 0) (M v) = fderiv ℝ (fderiv ℝ F_u) v (M v) (m 0) :=
      (hF_u_cd2.contDiffAt.isSymmSndFDerivAt (by simp)) (m 0) (M v)
    have hF2 : fderiv ℝ (fderiv ℝ F_u) v (M v) (m 0) = iteratedFDeriv ℝ (k + 2) f v (Fin.cons (M v) m) := by
      have hfd_fun : (fun w => fderiv ℝ F_u w (m 0)) = fun w => iteratedFDeriv ℝ (k + 1) f w m := by
        funext w; rw [hF_u_fd w (m 0), hm_cons]
      have hL : HasFDerivAt (fun w => fderiv ℝ F_u w (m 0))
          ((ContinuousLinearMap.apply ℝ ℝ (m 0)).comp (fderiv ℝ (fderiv ℝ F_u) v)) v :=
        (ContinuousLinearMap.apply ℝ ℝ (m 0)).hasFDerivAt.comp v hdF.hasFDerivAt
      have hR := hF_u_fderiv (k + 1) m v
      rw [hfd_fun] at hL
      have := congrArg (fun L : Ed d →L[ℝ] ℝ => L (M v)) (hL.unique hR)
      simpa [h1_apply (k + 1) v (M v) m] using this
    rw [hval, hsymm, hF2, hF_u_fd v (M (m 0))]
    have hupd0 : (Fin.cons (M (m 0)) u : Fin (k + 1) → Ed d) = Function.update m 0 (M (m 0)) := by
      ext i; refine Fin.cases ?_ ?_ i
      · simp [Function.update]
      · intro j; simp [u, Function.update, Fin.tail]
    have hupds : ∀ r : Fin k,
        (Fin.cons (m 0) (Function.update u r (M (u r))) : Fin (k + 1) → Ed d) =
          Function.update m r.succ (M (m r.succ)) := fun r => by
      ext i; refine Fin.cases ?_ ?_ i
      · simp [Function.update, (Fin.succ_ne_zero r).symm]
      · intro j; by_cases hj : j = r
        · subst hj; simp [u, Function.update, Fin.tail]
        · simp [u, Function.update, hj, Fin.tail]
    rw [hupd0]
    have hsum_eq : ∑ r : Fin k, (fderiv ℝ (iteratedFDeriv ℝ k f) v (m 0)) (Function.update u r (M (u r))) =
        ∑ r : Fin k, iteratedFDeriv ℝ (k + 1) f v (Function.update m r.succ (M (m r.succ))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [h1_apply k v (m 0), hupds r]
    rw [hsum_eq, Fin.sum_univ_succ]; ring

/-- Helper: uniform bound on the 2nd derivative of `ψ(u) = D^k f(exp(u M) v)[exp(u M) m]`. -/
private lemma shellKVec_exp_d2_bound {d : ℕ} (_hd : 2 ≤ d)
    {C_sh Cep1 Cep2 T : ℝ} (hC_sh_pos : 0 < C_sh) (hCep1_pos : 0 < Cep1) (hT : 0 < T)
    (hCep1 : ∀ u : ℝ, 0 ≤ u → u ^ 1 * Real.exp (-(u ^ 2) / 64) ≤ Cep1)
    (hCep2 : ∀ u : ℝ, 0 ≤ u → u ^ 2 * Real.exp (-(u ^ 2) / 64) ≤ Cep2)
    {M_op : Ed d →L[ℝ] Ed d} (hM : ‖M_op‖ ≤ 1)
    {k : ℕ} (hk : k ≤ 4) (v : Ed d) (m : Fin k → Ed d)
    (hsh_all : ∀ n ≤ 6, ∀ w : Ed d,
      ‖iteratedFDeriv ℝ n (shellKVec d ((d : ℝ) - 1) ((2 * T) ^ (-2 : ℝ)) (T ^ (-2 : ℝ))) w‖ ≤
        C_sh * T ^ (-((d : ℝ) - 1) - (n : ℝ)) * Real.exp (-(‖w‖ ^ 2) / (8 * T ^ 2)))
    {u : ℝ} (hEu_op : ‖NormedSpace.exp (u • M_op)‖ ≤ 2)
    (hEu_lo : ∀ z : Ed d, (1 / 2 : ℝ) * ‖z‖ ≤ ‖NormedSpace.exp (u • M_op) z‖) :
    let f := shellKVec d ((d : ℝ) - 1) ((2 * T) ^ (-2 : ℝ)) (T ^ (-2 : ℝ))
    let E_u := NormedSpace.exp (u • M_op)
    let q1 : Fin (k + 1) → Ed d := Fin.cons (M_op (E_u v)) (fun i => E_u (m i))
    let q1' : Fin (k + 1) → Ed d := Fin.cons (M_op (M_op (E_u v))) (fun i => M_op (E_u (m i)))
    let q2 : Fin k → Fin k → Ed d := fun r => Function.update (fun i => E_u (m i)) r (M_op (E_u (m r)))
    let q2' : Fin k → Fin k → Ed d := fun r => Function.update (fun i => M_op (E_u (m i))) r (M_op (M_op (E_u (m r))))
    |(iteratedFDeriv ℝ (k + 2) f (E_u v) (Fin.cons (M_op (E_u v)) q1) +
        ∑ j : Fin (k + 1), iteratedFDeriv ℝ (k + 1) f (E_u v) (Function.update q1 j (q1' j))) +
      ∑ r : Fin k,
        (iteratedFDeriv ℝ (k + 1) f (E_u v) (Fin.cons (M_op (E_u v)) (q2 r)) +
          ∑ j : Fin k, iteratedFDeriv ℝ k f (E_u v) (Function.update (q2 r) j (q2' r j)))| ≤
      (16 * C_sh * (4 * Cep2 + 20 * Cep1 + 20)) * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) *
        Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * (∏ i : Fin k, ‖m i‖) := by
  dsimp only
  let f : Ed d → ℝ := shellKVec d ((d : ℝ) - 1) ((2 * T) ^ (-2 : ℝ)) (T ^ (-2 : ℝ))
  let E_u : Ed d →L[ℝ] Ed d := NormedSpace.exp (u • M_op)
  let q1 : Fin (k + 1) → Ed d := Fin.cons (M_op (E_u v)) (fun i => E_u (m i))
  let q1' : Fin (k + 1) → Ed d := Fin.cons (M_op (M_op (E_u v))) (fun i => M_op (E_u (m i)))
  let q2 : Fin k → Fin k → Ed d := fun r => Function.update (fun i => E_u (m i)) r (M_op (E_u (m r)))
  let q2' : Fin k → Fin k → Ed d := fun r => Function.update (fun i => M_op (E_u (m i))) r (M_op (M_op (E_u (m r))))
  let P_m : ℝ := ∏ i : Fin k, ‖m i‖
  have hP_m : 0 ≤ P_m := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have h16P : 0 ≤ 16 * P_m := mul_nonneg (by norm_num) hP_m
  have hEv_hi : ‖E_u v‖ ≤ 2 * ‖v‖ := (E_u.le_opNorm v).trans (mul_le_mul_of_nonneg_right hEu_op (norm_nonneg v))
  have hMEv_hi : ‖M_op (E_u v)‖ ≤ 2 * ‖v‖ := (M_op.le_opNorm _).trans (by nlinarith [hM, hEv_hi, norm_nonneg (E_u v)])
  have hM2Ev_hi : ‖M_op (M_op (E_u v))‖ ≤ 2 * ‖v‖ := (M_op.le_opNorm _).trans (by nlinarith [hM, hMEv_hi, norm_nonneg (M_op (E_u v))])
  have hEm_hi : ∀ i : Fin k, ‖E_u (m i)‖ ≤ 2 * ‖m i‖ := fun i =>
    (E_u.le_opNorm (m i)).trans (mul_le_mul_of_nonneg_right hEu_op (norm_nonneg _))
  have hMEm_hi : ∀ i : Fin k, ‖M_op (E_u (m i))‖ ≤ 2 * ‖m i‖ := fun i =>
    (M_op.le_opNorm _).trans (by nlinarith [hM, hEm_hi i, norm_nonneg (E_u (m i))])
  have hM2Em_hi : ∀ i : Fin k, ‖M_op (M_op (E_u (m i)))‖ ≤ 2 * ‖m i‖ := fun i =>
    (M_op.le_opNorm _).trans (by nlinarith [hM, hMEm_hi i, norm_nonneg (M_op (E_u (m i)))])
  have hprod2 : ∏ i : Fin k, (2 * ‖m i‖) ≤ 16 * P_m := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)) hP_m
  have hq1_prod : ∏ i : Fin (k + 1), ‖q1 i‖ ≤ (2 * ‖v‖) * (16 * P_m) := by
    rw [Fin.prod_univ_succ]; simp only [q1, Fin.cons_zero, Fin.cons_succ]
    exact mul_le_mul hMEv_hi ((prod_le_prod_of_nonneg (fun _ _ => norm_nonneg _) (fun i _ => hEm_hi i)).trans hprod2)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hq1_upd_prod : ∀ j : Fin (k + 1),
      ∏ i : Fin (k + 1), ‖Function.update q1 j (q1' j) i‖ ≤ (2 * ‖v‖) * (16 * P_m) := fun j => by
    rw [Fin.prod_univ_succ]
    refine mul_le_mul ?_ ((prod_le_prod_of_nonneg (fun _ _ => norm_nonneg _) fun i _ => ?_).trans hprod2)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    · by_cases hj0 : (0 : Fin (k + 1)) = j
      · rw [hj0, Function.update_self]; subst hj0; simpa [q1'] using hM2Ev_hi
      · rw [Function.update_of_ne hj0]; simpa [q1] using hMEv_hi
    · by_cases hij : i.succ = j
      · rw [hij, Function.update_self]; subst hij; simpa [q1'] using hMEm_hi i
      · rw [Function.update_of_ne hij]; simpa [q1] using hEm_hi i
  have hq2_prod : ∀ r : Fin k, ∏ i : Fin k, ‖q2 r i‖ ≤ 16 * P_m := fun r =>
    (prod_le_prod_of_nonneg (fun _ _ => norm_nonneg _) fun i _ => by
      by_cases hir : i = r
      · subst hir; simp only [q2, Function.update_self]; exact hMEm_hi i
      · simp only [q2, Function.update_of_ne hir]; exact hEm_hi i).trans hprod2
  have hq2_upd_prod : ∀ r j : Fin k,
      ∏ i : Fin k, ‖Function.update (q2 r) j (q2' r j) i‖ ≤ 16 * P_m := fun r j =>
    (prod_le_prod_of_nonneg (fun _ _ => norm_nonneg _) fun i _ => by
      by_cases hij : i = j
      · rw [hij, Function.update_self]
        by_cases hjr : j = r
        · subst hjr; simp only [q2', Function.update_self]; exact hM2Em_hi j
        · simp only [q2', Function.update_of_ne hjr]; exact hMEm_hi j
      · rw [Function.update_of_ne hij]
        by_cases hir : i = r
        · subst hir; simp only [q2, Function.update_self]; exact hMEm_hi i
        · simp only [q2, Function.update_of_ne hir]; exact hEm_hi i).trans hprod2
  have hexp_u : Real.exp (-(‖E_u v‖ ^ 2) / (8 * T ^ 2)) ≤
      Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ‖E_u v‖ ^ 2 := by nlinarith [hEu_lo v, norm_nonneg v]
    rw [show -(‖v‖ ^ 2) / (64 * T ^ 2) + -(‖v‖ ^ 2) / (64 * T ^ 2) = -(‖v‖ ^ 2) / (32 * T ^ 2) by ring]
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hpow_z : ∀ (j : ℕ), T ^ (-((d : ℝ) - 1) - ((k + j : ℕ) : ℝ)) =
      T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * T ^ (-(j : ℤ)) := fun j => by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add hT, ← Real.rpow_add hT]
    congr 1; push_cast; ring
  have hT_nn0 : 0 ≤ C_sh * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) :=
    mul_nonneg (mul_nonneg hC_sh_pos.le (Real.rpow_nonneg hT.le _)) (zpow_nonneg hT.le _)
  have hT_nn_exp : 0 ≤ C_sh * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) :=
    mul_nonneg hT_nn0 (Real.exp_pos _).le
  have hD2 : ‖iteratedFDeriv ℝ (k + 2) f (E_u v)‖ * (2 * ‖v‖) * (2 * ‖v‖) ≤
      4 * C_sh * Cep2 * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) := by
    have h0 := hsh_all (k + 2) (by omega) (E_u v)
    rw [hpow_z 2, show (-(↑(2 : ℕ) : ℤ)) = (-2 : ℤ) from rfl] at h0
    have hT2 : ‖v‖ ^ 2 * T ^ (-(2 : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) ≤ Cep2 := by
      have h := hCep2 (‖v‖ / T) (div_nonneg (norm_nonneg v) hT.le)
      refine h.trans_eq' ?_
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, div_pow, div_eq_mul_inv]
      congr 2; field_simp [hT.ne']
    have h1 := h0.trans (mul_le_mul_of_nonneg_left hexp_u
      (mul_nonneg hC_sh_pos.le (mul_nonneg (mul_nonneg (Real.rpow_nonneg hT.le _) (zpow_nonneg hT.le _)) (zpow_nonneg hT.le _))))
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg ‖v‖))
    calc ‖iteratedFDeriv ℝ (k + 2) f (E_u v)‖ * (2 * ‖v‖) * (2 * ‖v‖)
        = ‖iteratedFDeriv ℝ (k + 2) f (E_u v)‖ * (4 * ‖v‖ ^ 2) := by ring
      _ ≤ (C_sh * (T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * T ^ (-(2 : ℤ))) *
            (Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)))) * (4 * ‖v‖ ^ 2) := h2
      _ = 4 * C_sh * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) *
            (‖v‖ ^ 2 * T ^ (-(2 : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) := by ring
      _ ≤ 4 * C_sh * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * Cep2 :=
          mul_le_mul_of_nonneg_left hT2 (by nlinarith only [hT_nn_exp])
      _ = _ := by ring
  have hD1 : ‖iteratedFDeriv ℝ (k + 1) f (E_u v)‖ * (2 * ‖v‖) ≤
      2 * C_sh * Cep1 * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) := by
    have h0 := hsh_all (k + 1) (by omega) (E_u v)
    rw [hpow_z 1, show (-(↑(1 : ℕ) : ℤ)) = (-1 : ℤ) from rfl] at h0
    have hT1 : ‖v‖ * T ^ (-(1 : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) ≤ Cep1 := by
      have h := hCep1 (‖v‖ / T) (div_nonneg (norm_nonneg v) hT.le)
      refine h.trans_eq' ?_
      rw [pow_one, zpow_neg_one, div_eq_mul_inv]
      congr 2; field_simp [hT.ne']
    calc ‖iteratedFDeriv ℝ (k + 1) f (E_u v)‖ * (2 * ‖v‖)
        ≤ (C_sh * (T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * T ^ (-(1 : ℤ))) *
            (Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)))) * (2 * ‖v‖) :=
          mul_le_mul_of_nonneg_right (h0.trans (mul_le_mul_of_nonneg_left hexp_u
            (mul_nonneg hC_sh_pos.le (mul_nonneg (mul_nonneg (Real.rpow_nonneg hT.le _) (zpow_nonneg hT.le _)) (zpow_nonneg hT.le _)))))
            (mul_nonneg (by norm_num) (norm_nonneg v))
      _ = 2 * C_sh * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) *
            (‖v‖ * T ^ (-(1 : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) := by ring
      _ ≤ 2 * C_sh * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * Cep1 :=
          mul_le_mul_of_nonneg_left hT1 (by nlinarith only [hT_nn_exp])
      _ = _ := by ring
  have hD0 : ‖iteratedFDeriv ℝ k f (E_u v)‖ ≤
      C_sh * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) := by
    have h0 := hsh_all k (by omega) (E_u v)
    have hp0 : T ^ (-((d : ℝ) - 1) - (k : ℝ)) = T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add hT]; congr 1
    rw [hp0, ← mul_assoc] at h0
    have hexp1 : Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    exact h0.trans (mul_le_mul_of_nonneg_left
      (hexp_u.trans (by nlinarith only [hexp1, Real.exp_pos (-(‖v‖ ^ 2) / (64 * T ^ 2))])) hT_nn0)
  have hB1 : |iteratedFDeriv ℝ (k + 2) f (E_u v) (Fin.cons (M_op (E_u v)) q1)| ≤
      (4 * C_sh * Cep2 * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) * (16 * P_m) := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    calc ‖iteratedFDeriv ℝ (k + 2) f (E_u v)‖ * (‖M_op (E_u v)‖ * ∏ i : Fin (k + 1), ‖q1 i‖)
        ≤ ‖iteratedFDeriv ℝ (k + 2) f (E_u v)‖ * ((2 * ‖v‖) * ((2 * ‖v‖) * (16 * P_m))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hMEv_hi hq1_prod (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = (‖iteratedFDeriv ℝ (k + 2) f (E_u v)‖ * (2 * ‖v‖) * (2 * ‖v‖)) * (16 * P_m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hD2 h16P
  have hB2_nn : 0 ≤ 2 * C_sh * Cep1 * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) := by
    have : 2 * C_sh * Cep1 * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) =
        (2 * Cep1) * (C_sh * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) := by ring
    rw [this]; exact mul_nonneg (mul_nonneg (by norm_num) hCep1_pos.le) hT_nn_exp
  have hB2 : |∑ j : Fin (k + 1), iteratedFDeriv ℝ (k + 1) f (E_u v) (Function.update q1 j (q1' j))| ≤
      5 * (2 * C_sh * Cep1 * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) * (16 * P_m) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ Finset.univ,
        |iteratedFDeriv ℝ (k + 1) f (E_u v) (Function.update q1 j (q1' j))| ≤
          (2 * C_sh * Cep1 * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) * (16 * P_m) := fun j _ => by
      rw [← Real.norm_eq_abs]
      calc ‖iteratedFDeriv ℝ (k + 1) f (E_u v) _‖
          ≤ ‖iteratedFDeriv ℝ (k + 1) f (E_u v)‖ * ((2 * ‖v‖) * (16 * P_m)) :=
            (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hq1_upd_prod j) (norm_nonneg _))
        _ = (‖iteratedFDeriv ℝ (k + 1) f (E_u v)‖ * (2 * ‖v‖)) * (16 * P_m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hD1 h16P
    calc _ ≤ ∑ _j : Fin (k + 1), _ := Finset.sum_le_sum hterm
      _ = ((k + 1 : ℕ) : ℝ) * ((2 * C_sh * Cep1 * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) *
            Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) * (16 * P_m)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 5 * ((2 * C_sh * Cep1 * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) *
            Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) * (16 * P_m)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ 5)) (mul_nonneg hB2_nn h16P)
      _ = _ := by ring
  have hB34 : |∑ r : Fin k, (iteratedFDeriv ℝ (k + 1) f (E_u v) (Fin.cons (M_op (E_u v)) (q2 r)) +
        ∑ j : Fin k, iteratedFDeriv ℝ k f (E_u v) (Function.update (q2 r) j (q2' r j)))| ≤
      (5 * (2 * C_sh * Cep1) + 20 * C_sh) * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) *
        Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * (16 * P_m) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ r ∈ Finset.univ,
        |iteratedFDeriv ℝ (k + 1) f (E_u v) (Fin.cons (M_op (E_u v)) (q2 r)) +
          ∑ j : Fin k, iteratedFDeriv ℝ k f (E_u v) (Function.update (q2 r) j (q2' r j))| ≤
          (2 * C_sh * Cep1 + 4 * C_sh) * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) *
            Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * (16 * P_m) := fun r _ => by
      have h3a : |iteratedFDeriv ℝ (k + 1) f (E_u v) (Fin.cons (M_op (E_u v)) (q2 r))| ≤
          (2 * C_sh * Cep1 * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) * (16 * P_m) := by
        rw [← Real.norm_eq_abs]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        calc ‖iteratedFDeriv ℝ (k + 1) f (E_u v)‖ * (‖M_op (E_u v)‖ * ∏ i : Fin k, ‖q2 r i‖)
            ≤ ‖iteratedFDeriv ℝ (k + 1) f (E_u v)‖ * ((2 * ‖v‖) * (16 * P_m)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hMEv_hi (hq2_prod r) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) (norm_nonneg _)
          _ = (‖iteratedFDeriv ℝ (k + 1) f (E_u v)‖ * (2 * ‖v‖)) * (16 * P_m) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hD1 h16P
      have h3b : |∑ j : Fin k, iteratedFDeriv ℝ k f (E_u v) (Function.update (q2 r) j (q2' r j))| ≤
          4 * (C_sh * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) * (16 * P_m) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _j : Fin k, (C_sh * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) *
                  Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) * (16 * P_m) :=
              Finset.sum_le_sum fun j _ => by
                rw [← Real.norm_eq_abs]
                exact (ContinuousMultilinearMap.le_opNorm _ _).trans
                  (mul_le_mul hD0 (hq2_upd_prod r j) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hT_nn_exp)
          _ = (k : ℝ) * ((C_sh * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) *
                Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) * (16 * P_m)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ 4 * ((C_sh * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) *
                Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) * (16 * P_m)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (mul_nonneg hT_nn_exp h16P)
          _ = _ := by ring
      exact (abs_add_le _ _).trans ((add_le_add h3a h3b).trans_eq (by ring))
    have hterm_nn : 0 ≤ (2 * C_sh * Cep1 + 4 * C_sh) * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) *
        Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * (16 * P_m) := by
      have : (2 * C_sh * Cep1 + 4 * C_sh) * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) *
          Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * (16 * P_m) =
          (2 * Cep1 + 4) * (C_sh * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2))) * (16 * P_m) := by ring
      rw [this]; exact mul_nonneg (mul_nonneg (by linarith only [hCep1_pos]) hT_nn_exp) h16P
    calc _ ≤ ∑ _r : Fin k, _ := Finset.sum_le_sum hterm
      _ = (k : ℝ) * ((2 * C_sh * Cep1 + 4 * C_sh) * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) *
            Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * (16 * P_m)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 5 * ((2 * C_sh * Cep1 + 4 * C_sh) * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) *
            Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * (16 * P_m)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 5)) hterm_nn
      _ = _ := by ring
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add hB1 hB2)) hB34).trans_eq (by dsimp only [P_m]; ring)

/-- `C^4` Taylor remainder bound for a single smooth dyadic shell `shellKVec` under `exp(t • M_op)`. -/
private lemma shellKVec_exp_taylor_iteratedFDeriv (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_sht > 0, ∀ (T : ℝ), 0 < T →
      ∀ (M_op : Ed d →L[ℝ] Ed d), ‖M_op‖ ≤ 1 →
      ∀ {t : ℝ}, |t| ≤ 1 / 16 →
      ∀ k ≤ 4, ∀ v : Ed d,
        let f := shellKVec d ((d : ℝ) - 1) ((2 * T) ^ (-2 : ℝ)) (T ^ (-2 : ℝ))
        ‖iteratedFDeriv ℝ k (fun w => f (NormedSpace.exp (t • M_op) w) - f w - t * fderiv ℝ f w (M_op w)) v‖ ≤
          C_sht * t ^ 2 * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨Cs0, _, hCs0⟩ := shellKVec_iteratedFDeriv_bound d ((d : ℝ) - 1) 0 hs_pos
  obtain ⟨Cs1, _, hCs1⟩ := shellKVec_iteratedFDeriv_bound d ((d : ℝ) - 1) 1 hs_pos
  obtain ⟨Cs2, _, hCs2⟩ := shellKVec_iteratedFDeriv_bound d ((d : ℝ) - 1) 2 hs_pos
  obtain ⟨Cs3, _, hCs3⟩ := shellKVec_iteratedFDeriv_bound d ((d : ℝ) - 1) 3 hs_pos
  obtain ⟨Cs4, _, hCs4⟩ := shellKVec_iteratedFDeriv_bound d ((d : ℝ) - 1) 4 hs_pos
  obtain ⟨Cs5, _, hCs5⟩ := shellKVec_iteratedFDeriv_bound d ((d : ℝ) - 1) 5 hs_pos
  obtain ⟨Cs6, _, hCs6⟩ := shellKVec_iteratedFDeriv_bound d ((d : ℝ) - 1) 6 hs_pos
  obtain ⟨Cep1, hCep1_pos, hCep1⟩ := rpow_mul_exp_neg_sq_le (by norm_num : (0 : ℝ) < 64) 1
  obtain ⟨Cep2, hCep2_pos, hCep2⟩ := rpow_mul_exp_neg_sq_le (by norm_num : (0 : ℝ) < 64) 2
  obtain ⟨C_sh, hC_sh_pos, hsh_all_T⟩ : ∃ C_sh > 0, ∀ (T : ℝ), 0 < T → ∀ n ≤ 6, ∀ w : Ed d,
      ‖iteratedFDeriv ℝ n (shellKVec d ((d : ℝ) - 1) ((2 * T) ^ (-2 : ℝ)) (T ^ (-2 : ℝ))) w‖ ≤
        C_sh * T ^ (-((d : ℝ) - 1) - (n : ℝ)) * Real.exp (-(‖w‖ ^ 2) / (8 * T ^ 2)) := by
    let C0 : ℝ := max 1 (max Cs0 (max Cs1 (max Cs2 (max Cs3 (max Cs4 (max Cs5 Cs6))))))
    refine ⟨C0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun T hT n hn w => ?_⟩
    have hstep : ∀ Ci, Ci ≤ C0 →
        Ci * T ^ (-((d : ℝ) - 1) - (n : ℝ)) * Real.exp (-(‖w‖ ^ 2) / (8 * T ^ 2)) ≤
          C0 * T ^ (-((d : ℝ) - 1) - (n : ℝ)) * Real.exp (-(‖w‖ ^ 2) / (8 * T ^ 2)) := fun Ci hCi =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCi (Real.rpow_nonneg hT.le _)) (Real.exp_pos _).le
    interval_cases n
    · exact (hCs0 T hT w).trans (hstep Cs0 (le_trans (le_max_left _ _) (le_max_right _ _)))
    · exact (hCs1 T hT w).trans (hstep Cs1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    · exact (hCs2 T hT w).trans (hstep Cs2 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    · exact (hCs3 T hT w).trans (hstep Cs3 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
    · exact (hCs4 T hT w).trans (hstep Cs4 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))))
    · exact (hCs5 T hT w).trans (hstep Cs5 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))))
    · exact (hCs6 T hT w).trans (hstep Cs6 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))))
  let C_sht : ℝ := 16 * C_sh * (4 * Cep2 + 20 * Cep1 + 20)
  refine ⟨C_sht, by positivity, fun T hT M_op hM {t} ht k hk v => ?_⟩
  dsimp only
  let f : Ed d → ℝ := shellKVec d ((d : ℝ) - 1) ((2 * T) ^ (-2 : ℝ)) (T ^ (-2 : ℝ))
  have ha_pos : 0 < (2 * T) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hab : (2 * T) ^ (-2 : ℝ) ≤ T ^ (-2 : ℝ) := by
    rw [rpow_neg_two_eq_inv_sq (by positivity), rpow_neg_two_eq_inv_sq hT]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := shellKVec_contDiff_infty hs_pos ha_pos hab
  have hsh_all : ∀ n ≤ 6, ∀ w : Ed d,
      ‖iteratedFDeriv ℝ n f w‖ ≤ C_sh * T ^ (-((d : ℝ) - 1) - (n : ℝ)) * Real.exp (-(‖w‖ ^ 2) / (8 * T ^ 2)) :=
    hsh_all_T T hT
  let E_op : ℝ → (Ed d →L[ℝ] Ed d) := fun u => NormedSpace.exp (u • M_op)
  have hE_bound : ∀ u ∈ Icc (-(1 / 16 : ℝ)) (1 / 16), ‖E_op u‖ ≤ 2 ∧ ∀ z : Ed d, (1 / 2 : ℝ) * ‖z‖ ≤ ‖E_op u z‖ := by
    intro u hu
    have hu_abs : |u| ≤ 1 / 16 := abs_le.mpr hu
    have hexp_le : Real.exp (1 / 16 : ℝ) ≤ 2 := by
      have h1 := Real.exp_bound (x := (1 / 16 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith [(abs_le.mp h1).2]
    have h_op : ∀ s : ℝ, |s| ≤ 1 / 16 → ‖E_op s‖ ≤ 2 := fun s hs => by
      have h1 := norm_exp_clm_le (s • M_op)
      have hnorm : ‖s • M_op‖ ≤ 1 / 16 := by rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg M_op]
      exact h1.trans ((Real.exp_le_exp.mpr hnorm).trans hexp_le)
    refine ⟨h_op u hu_abs, fun z => ?_⟩
    have hinv : E_op (-u) (E_op u z) = z := by
      change (NormedSpace.exp ((-u) • M_op) * NormedSpace.exp (u • M_op)) z = z
      rw [← exp_add_smul M_op (-u) u, neg_add_cancel, zero_smul ℝ M_op, NormedSpace.exp_zero]; rfl
    have hle : ‖z‖ ≤ 2 * ‖E_op u z‖ := by
      calc ‖z‖ = ‖E_op (-u) (E_op u z)‖ := by rw [hinv]
        _ ≤ ‖E_op (-u)‖ * ‖E_op u z‖ := (E_op (-u)).le_opNorm _
        _ ≤ 2 * ‖E_op u z‖ := mul_le_mul_of_nonneg_right (h_op (-u) (by rwa [abs_neg])) (norm_nonneg _)
    linarith
  have hE_deriv : ∀ (z : Ed d) (u : ℝ), HasDerivAt (fun s => E_op s z) (M_op (E_op u z)) u :=
    fun z u => hasDerivAt_exp_apply M_op z u
  -- Evaluate `iteratedFDeriv ℝ k` on arbitrary `m : Fin k → Ed d`
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have hcd_Et : ContDiff ℝ (⊤ : ℕ∞) (fun w => f (E_op t w)) := hf_cd.comp (E_op t).contDiff
  have hcd_d : ContDiff ℝ (⊤ : ℕ∞) (fun w => fderiv ℝ f w (M_op w)) :=
    (hf_cd.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).clm_apply M_op.contDiff
  have hk_top : ((k : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by simp
  have hsplit : iteratedFDeriv ℝ k (fun w => f (E_op t w) - f w - t * fderiv ℝ f w (M_op w)) v m =
      iteratedFDeriv ℝ k f (E_op t v) (fun i => E_op t (m i)) - iteratedFDeriv ℝ k f v m -
        t * (iteratedFDeriv ℝ (k + 1) f v (Fin.cons (M_op v) m) +
          ∑ r : Fin k, iteratedFDeriv ℝ k f v (Function.update m r (M_op (m r)))) := by
    let f1 : Ed d → ℝ := fun w => f (E_op t w)
    let f3 : Ed d → ℝ := fun w => t • fderiv ℝ f w (M_op w)
    have h1 := iteratedFDeriv_sub_apply (f := f1 - f) (g := f3) (x := v) (i := k)
      ((hcd_Et.sub hf_cd).contDiffAt.of_le hk_top) ((contDiff_const.mul hcd_d).contDiffAt.of_le hk_top)
    have h2 := iteratedFDeriv_sub_apply (f := f1) (g := f) (x := v) (i := k)
      (hcd_Et.contDiffAt.of_le hk_top) (hf_cd.contDiffAt.of_le hk_top)
    have h3 := iteratedFDeriv_const_smul_apply' (f := fun w => fderiv ℝ f w (M_op w)) (x := v) (i := k) (a := t)
      (hcd_d.contDiffAt.of_le hk_top)
    have h4 := (E_op t).iteratedFDeriv_comp_right hf_cd v hk_top
    have hfun_sub : (fun w => f (E_op t w) - f w - t * fderiv ℝ f w (M_op w)) = (f1 - f) - f3 := rfl
    rw [hfun_sub, h1, sub_apply, h2, sub_apply,
      h3, smul_apply, smul_eq_mul,
      iteratedFDeriv_fderiv_apply_clm hf_cd M_op k v m]
    dsimp only [f1]
    change (iteratedFDeriv ℝ k (f ∘ E_op t) v) m - _ - _ = _
    rw [h4]; rfl
  rw [Real.norm_eq_abs, hsplit]
  -- Define 1D curve `ψ u := iteratedFDeriv ℝ k f (E_op u v) (fun i => E_op u (m i))`
  let ψ : ℝ → ℝ := fun u => iteratedFDeriv ℝ k f (E_op u v) (fun i => E_op u (m i))
  let q1 : Fin (k + 1) → ℝ → Ed d := Fin.cons (fun u => M_op (E_op u v)) (fun i u => E_op u (m i))
  let q1' : Fin (k + 1) → ℝ → Ed d := Fin.cons (fun u => M_op (M_op (E_op u v))) (fun i u => M_op (E_op u (m i)))
  let q2 : Fin k → Fin k → ℝ → Ed d := fun r => Function.update (fun i u => E_op u (m i)) r (fun u => M_op (E_op u (m r)))
  let q2' : Fin k → Fin k → ℝ → Ed d := fun r => Function.update (fun i u => M_op (E_op u (m i))) r (fun u => M_op (M_op (E_op u (m r))))
  let ψ' : ℝ → ℝ := fun u =>
    iteratedFDeriv ℝ (k + 1) f (E_op u v) (fun i => q1 i u) +
    ∑ r : Fin k, iteratedFDeriv ℝ k f (E_op u v) (fun i => q2 r i u)
  let ψ'' : ℝ → ℝ := fun u =>
    (iteratedFDeriv ℝ (k + 2) f (E_op u v) (Fin.cons (M_op (E_op u v)) (fun i => q1 i u)) +
      ∑ j : Fin (k + 1), iteratedFDeriv ℝ (k + 1) f (E_op u v) (Function.update (fun i => q1 i u) j (q1' j u))) +
    ∑ r : Fin k,
      (iteratedFDeriv ℝ (k + 1) f (E_op u v) (Fin.cons (M_op (E_op u v)) (fun i => q2 r i u)) +
        ∑ j : Fin k, iteratedFDeriv ℝ k f (E_op u v) (Function.update (fun i => q2 r i u) j (q2' r j u)))
  have hq1_d : ∀ (i : Fin (k + 1)) (u : ℝ), HasDerivAt (q1 i) (q1' i u) u := fun i u => by
    refine Fin.cases ?_ ?_ i
    · exact (M_op.hasFDerivAt.comp_hasDerivAt u (hE_deriv v u)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    · intro j; exact hE_deriv (m j) u
  have hq2_d : ∀ (r i : Fin k) (u : ℝ), HasDerivAt (q2 r i) (q2' r i u) u := fun r i u => by
    by_cases hir : i = r
    · subst hir; simp only [q2, q2', Function.update_self]
      exact (M_op.hasFDerivAt.comp_hasDerivAt u (hE_deriv (m i) u)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    · simp only [q2, q2', Function.update_of_ne hir]
      exact hE_deriv (m i) u
  have hψ_d : ∀ u ∈ Icc (-(1 / 16 : ℝ)) (1 / 16), HasDerivAt ψ (ψ' u) u := fun u _ => by
    have h := hasDerivAt_iteratedFDeriv_eval hf_cd (hE_deriv v u) (fun i => hE_deriv (m i) u)
    refine h.congr_deriv ?_
    exact congrArg₂ (· + ·)
      (congrArg _ (funext fun i => Fin.cases rfl (fun _ => rfl) i))
      (Finset.sum_congr rfl fun r _ => congrArg _ (funext fun i => by
        by_cases hir : i = r
        · subst hir; simp [q2]
        · simp [q2, hir]))
  have hψ'_d : ∀ u ∈ Icc (-(1 / 16 : ℝ)) (1 / 16), HasDerivAt ψ' (ψ'' u) u := fun u _ => by
    have h1 := hasDerivAt_iteratedFDeriv_eval hf_cd (hE_deriv v u) (fun i => hq1_d i u)
    have h2 : HasDerivAt (fun s => ∑ r : Fin k, iteratedFDeriv ℝ k f (E_op s v) (fun i => q2 r i s))
        (∑ r : Fin k, (iteratedFDeriv ℝ (k + 1) f (E_op u v) (Fin.cons (M_op (E_op u v)) (fun i => q2 r i u)) +
          ∑ j : Fin k, iteratedFDeriv ℝ k f (E_op u v) (Function.update (fun i => q2 r i u) j (q2' r j u)))) u :=
      HasDerivAt.fun_sum fun r _ => hasDerivAt_iteratedFDeriv_eval hf_cd (hE_deriv v u) (fun i => hq2_d r i u)
    exact h1.add h2
  -- Bound `|ψ'' u|` uniformly on `[-1/16, 1/16]` via `shellKVec_exp_d2_bound`
  let P_m : ℝ := ∏ i : Fin k, ‖m i‖
  have hP_m : 0 ≤ P_m := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hψ''_bd : ∀ u ∈ Icc (-(1 / 16 : ℝ)) (1 / 16),
      |ψ'' u| ≤ C_sht * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * P_m := by
    intro u hu
    obtain ⟨hEu_op, hEu_lo⟩ := hE_bound u hu
    have h0 := shellKVec_exp_d2_bound hd hC_sh_pos hCep1_pos hT hCep1 hCep2 hM hk v m hsh_all hEu_op hEu_lo
    dsimp only at h0
    have hq1_eq : (fun i => q1 i u) = Fin.cons (M_op (E_op u v)) (fun i => E_op u (m i)) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    have hq1'_eq : (fun i => q1' i u) = Fin.cons (M_op (M_op (E_op u v))) (fun i => M_op (E_op u (m i))) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    have hq2_eq : ∀ r : Fin k, (fun i => q2 r i u) = Function.update (fun i => E_op u (m i)) r (M_op (E_op u (m r))) :=
      fun r => funext fun i => by by_cases hir : i = r <;> simp [q2, hir]
    have hq2'_eq : ∀ r : Fin k, (fun i => q2' r i u) = Function.update (fun i => M_op (E_op u (m i))) r (M_op (M_op (E_op u (m r)))) :=
      fun r => funext fun i => by by_cases hir : i = r <;> simp [q2', hir]
    have hψ''_eq : ψ'' u =
        (iteratedFDeriv ℝ (k + 2) f (E_op u v) (Fin.cons (M_op (E_op u v)) (Fin.cons (M_op (E_op u v)) (fun i => E_op u (m i)))) +
          ∑ j : Fin (k + 1), iteratedFDeriv ℝ (k + 1) f (E_op u v)
            (Function.update (Fin.cons (M_op (E_op u v)) (fun i => E_op u (m i))) j
              ((Fin.cons (M_op (M_op (E_op u v))) (fun i => M_op (E_op u (m i))) : Fin (k + 1) → Ed d) j))) +
        ∑ r : Fin k,
          (iteratedFDeriv ℝ (k + 1) f (E_op u v) (Fin.cons (M_op (E_op u v)) (Function.update (fun i => E_op u (m i)) r (M_op (E_op u (m r))))) +
            ∑ j : Fin k, iteratedFDeriv ℝ k f (E_op u v)
              (Function.update (Function.update (fun i => E_op u (m i)) r (M_op (E_op u (m r)))) j
                ((Function.update (fun i => M_op (E_op u (m i))) r (M_op (M_op (E_op u (m r))))) j))) := by
      dsimp only [ψ'']; rw [hq1_eq]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [← hq1'_eq]
      · refine Finset.sum_congr rfl fun r _ => ?_; rw [hq2_eq r]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [← hq2'_eq r]
    rw [hψ''_eq]; exact h0
  have hE0 : E_op 0 = 1 := by dsimp [E_op]; rw [zero_smul ℝ M_op, NormedSpace.exp_zero]
  have hψ0 : ψ 0 = iteratedFDeriv ℝ k f v m := by
    simp [ψ, hE0]
  have hψ'0 : ψ' 0 = iteratedFDeriv ℝ (k + 1) f v (Fin.cons (M_op v) m) +
      ∑ r : Fin k, iteratedFDeriv ℝ k f v (Function.update m r (M_op (m r))) := by
    simp only [ψ', hE0, one_apply_eq_self]
    congr 1
    · congr 1; funext i; refine Fin.cases (by simp [q1, hE0]) (fun j => by simp [q1, hE0]) i
    · refine Finset.sum_congr rfl fun r _ => ?_
      congr 1; funext i; by_cases hir : i = r
      · subst hir; simp [q2, hE0]
      · simp [q2, hir, hE0]
  have hCep2_nn : 0 ≤ Cep2 := le_trans (by positivity) (hCep2 0 le_rfl)
  have hM2_nn : 0 ≤ C_sht * T ^ (-((d : ℝ) - 1)) * T ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * T ^ 2)) * P_m :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [C_sht]; positivity) (Real.rpow_nonneg hT.le _))
      (zpow_nonneg hT.le _)) (Real.exp_pos _).le) hP_m
  have htay := real_taylor2_bound (a := 1 / 16) (by norm_num) hM2_nn hψ_d hψ'_d hψ''_bd ht
  rw [hψ0, hψ'0] at htay
  exact htay.trans_eq (by dsimp only [P_m]; ring)

private lemma Rsh_bilip_deriv_bound {d : ℕ} (hd : 2 ≤ d)
    {C_sht Tj t : ℝ} (hC_sht_pos : 0 < C_sht) (hTj_pos : 0 < Tj)
    {A M_op : Ed d →L[ℝ] Ed d} (hA_bilip : ∀ v : Ed d, (7 / 8 : ℝ) * ‖v‖ ≤ ‖A v‖)
    (hA_norm : ‖A‖ ≤ 2)
    (hC_sht : ∀ k ≤ 4, ∀ v : Ed d,
      let f := shellKVec d ((d : ℝ) - 1) ((2 * Tj) ^ (-2 : ℝ)) (Tj ^ (-2 : ℝ))
      ‖iteratedFDeriv ℝ k (fun w => f (NormedSpace.exp (t • M_op) w) - f w - t * fderiv ℝ f w (M_op w)) v‖ ≤
        C_sht * t ^ 2 * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) * Real.exp (-(‖v‖ ^ 2) / (64 * Tj ^ 2))) :
    ∀ k ≤ 4, ∀ x y : Ed d,
      let f := shellKVec d ((d : ℝ) - 1) ((2 * Tj) ^ (-2 : ℝ)) (Tj ^ (-2 : ℝ))
      ‖iteratedFDeriv ℝ k (Function.uncurry (fun x y : Ed d =>
        f (NormedSpace.exp (t • M_op) (A (x - y))) - f (A (x - y)) -
          t * fderiv ℝ f (A (x - y)) (M_op (A (x - y))))) (x, y)‖ ≤
        (256 * C_sht * t ^ 2 * Tj ^ (-((d : ℝ) - 1))) * Tj ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (256 * Tj ^ 2)) := by
  intro k hk x y
  dsimp only
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let f : Ed d → ℝ := shellKVec d ((d : ℝ) - 1) ((2 * Tj) ^ (-2 : ℝ)) (Tj ^ (-2 : ℝ))
  let E_t : Ed d →L[ℝ] Ed d := NormedSpace.exp (t • M_op)
  let L_clm : (Ed d × Ed d) →L[ℝ] Ed d := A.comp (subCLM (Ed d))
  have hL_norm : ‖L_clm‖ ≤ 4 :=
    (A.opNorm_comp_le (subCLM (Ed d))).trans (by nlinarith [hA_norm, norm_subCLM_le (Ed d), norm_nonneg A, norm_nonneg (subCLM (Ed d))])
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    shellKVec_contDiff_infty hs_pos (Real.rpow_pos_of_pos (by positivity) _)
      (by rw [rpow_neg_two_eq_inv_sq (by positivity), rpow_neg_two_eq_inv_sq hTj_pos]
          exact inv_anti₀ (by positivity) (by nlinarith))
  let f_vec : Ed d → ℝ := fun w => f (E_t w) - f w - t * fderiv ℝ f w (M_op w)
  have hf_vec_cd : ContDiff ℝ 4 f_vec :=
    (((hf_cd.comp E_t.contDiff).sub hf_cd).sub
      (contDiff_const.mul ((hf_cd.fderiv_right
        (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).clm_apply M_op.contDiff))).of_le
      (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  change ‖iteratedFDeriv ℝ k (f_vec ∘ L_clm) (x, y)‖ ≤ _
  rw [L_clm.iteratedFDeriv_comp_right hf_vec_cd (x, y) (by exact_mod_cast hk)]
  have hc := (iteratedFDeriv ℝ k f_vec (A (x - y))).norm_compContinuousLinearMap_le (fun _ => L_clm)
  have hprod : ∏ _a : Fin k, ‖L_clm‖ ≤ 256 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (pow_le_pow_left₀ (norm_nonneg _) hL_norm k).trans
      ((pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num))
  have hexp : Real.exp (-(‖A (x - y)‖ ^ 2) / (64 * Tj ^ 2)) ≤ Real.exp (-(‖x - y‖ ^ 2) / (256 * Tj ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hbil : (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖A (x - y)‖ := by linarith only [hA_bilip (x - y), norm_nonneg (x - y)]
    have hsq : (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ ‖A (x - y)‖ ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hbil 2; ring_nf at h ⊢; linarith only [h]
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    have h256 : ‖A (x - y)‖ ^ 2 * (256 * Tj ^ 2) = (4 * ‖A (x - y)‖ ^ 2) * (64 * Tj ^ 2) := by ring
    rw [h256]; exact mul_le_mul_of_nonneg_right (by linarith only [hsq]) (by positivity)
  have hfk := hC_sht k hk (A (x - y))
  have hnn : 0 ≤ C_sht * t ^ 2 * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_sht_pos.le (sq_nonneg t)) (Real.rpow_nonneg hTj_pos.le _))
      (zpow_nonneg hTj_pos.le _)
  calc ‖(iteratedFDeriv ℝ k f_vec (L_clm (x, y))).compContinuousLinearMap _‖
      ≤ ‖iteratedFDeriv ℝ k f_vec (A (x - y))‖ * 256 := hc.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
    _ ≤ (C_sht * t ^ 2 * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (256 * Tj ^ 2))) * 256 :=
        mul_le_mul_of_nonneg_right (hfk.trans (mul_le_mul_of_nonneg_left hexp hnn)) (by norm_num)
    _ = _ := by ring

/-- Helper: box integrability of a kernel dominated by `‖x - y‖^(-(d-1)) * exp(-‖x-y‖^2 / (16 * M_L^2))`. -/
private lemma box_gauss_rpow_int_triple {d : ℕ} (hd : 2 ≤ d)
    (z0 : Ed d) {W M_L B_bd : ℝ} (hW_pos : 0 < W) (hML_pos : 0 < M_L) (hB : 0 ≤ B_bd)
    (f : Ed d → Ed d → ℝ) (hm : Measurable (Function.uncurry f))
    (hbd : ∀ x y : Ed d, x ≠ y → |f x y| ≤ B_bd *
      (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (16 * M_L ^ 2)))) :
    let D := boxSet d z0 W
    (∀ x ∈ D, IntegrableOn (f x) D volume) ∧
    (∀ y ∈ D, IntegrableOn (fun x => f x y) D volume) ∧
    IntegrableOn (fun x => ∫ y in D, f x y) D volume := by
  obtain ⟨C_int16, _, hC_int16⟩ := integrable_and_integral_rpow_neg_gauss d hd (by norm_num : (0 : ℝ) < 16)
  obtain ⟨hh16_int, hh16_le⟩ := hC_int16 hML_pos
  let D : Set (Ed d) := boxSet d z0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hD_fin : volume D < ⊤ := by rw [volume_boxSet_ennreal d z0 hW_pos.le]; exact ENNReal.ofReal_lt_top
  have hy_i : ∀ x ∈ D, IntegrableOn (f x) D volume := fun x _ => by
    have hdom := ((hh16_int.comp_sub_left x).const_mul B_bd).integrableOn (s := D)
    refine hdom.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D x)] with y hne
    rw [Real.norm_eq_abs]; exact hbd x y (Ne.symm hne)
  have hx_i : ∀ y ∈ D, IntegrableOn (fun x => f x y) D volume := fun y _ => by
    have hdom := ((hh16_int.comp_sub_right y).const_mul B_bd).integrableOn (s := D)
    refine hdom.mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    filter_upwards [compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D y)] with x hne
    rw [Real.norm_eq_abs]; exact hbd x y hne
  have hd_i : IntegrableOn (fun x => ∫ y in D, f x y) D volume := by
    have hmd : AEStronglyMeasurable (fun x => ∫ y in D, f x y) (volume.restrict D) :=
      (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D)).aestronglyMeasurable
    refine IntegrableOn.of_bound hD_fin hmd (B_bd * (C_int16 * M_L)) ?_
    filter_upwards [ae_restrict_mem hDm] with x hx
    rw [Real.norm_eq_abs]
    have hdom := ((hh16_int.comp_sub_left x).const_mul B_bd).integrableOn (s := D)
    calc |∫ y in D, f x y|
        ≤ ∫ y in D, ‖f x y‖ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := f x)
      _ ≤ ∫ y in D, B_bd * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (16 * M_L ^ 2))) := by
          refine integral_mono_ae (hy_i x hx).norm hdom ?_
          filter_upwards [compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D x)] with y hne
          rw [Real.norm_eq_abs]; exact hbd x y (Ne.symm hne)
      _ = B_bd * ∫ y in D, ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (16 * M_L ^ 2)) :=
          integral_const_mul _ _
      _ ≤ B_bd * (C_int16 * M_L) := by
          refine mul_le_mul_of_nonneg_left ?_ hB
          calc ∫ y in D, _ ≤ ∫ y : Ed d, _ := setIntegral_le_integral (hh16_int.comp_sub_left x)
                  (Eventually.of_forall fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)
            _ = ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (16 * M_L ^ 2)) :=
                integral_sub_left_eq_self
                  (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (16 * M_L ^ 2))) volume x
            _ ≤ C_int16 * M_L := hh16_le
  exact ⟨hy_i, hx_i, hd_i⟩

/-- Helper: box integrability of `shortK ‖B(x - y)‖` for bilipschitz `B` (lower constant `1/4`). -/
private lemma shortK_bilip_int_triple {d : ℕ} (hd : 2 ≤ d)
    (z0 : Ed d) {W L M_L : ℝ} (hW_pos : 0 < W) (hL_pos : 0 < L) (hL_le : L ≤ M_L)
    (B : Ed d →L[ℝ] Ed d) (hB_lo : ∀ v : Ed d, (1 / 4 : ℝ) * ‖v‖ ≤ ‖B v‖) :
    let D := boxSet d z0 W
    let f : Ed d → Ed d → ℝ := fun x y => shortK ((d : ℝ) - 1) L ‖B (x - y)‖
    (∀ x ∈ D, IntegrableOn (f x) D volume) ∧
    (∀ y ∈ D, IntegrableOn (fun x => f x y) D volume) ∧
    IntegrableOn (fun x => ∫ y in D, f x y) D volume := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C_sg, hC_sg_pos, hC_sg⟩ := shortK_gauss_bound ((d : ℝ) - 1) hs_pos
  refine box_gauss_rpow_int_triple hd z0 hW_pos (M_L := 2 * M_L) (B_bd := C_sg * (4 : ℝ) ^ (d - 1))
    (by linarith : 0 < 2 * M_L) (by positivity)
    (fun x y => shortK ((d : ℝ) - 1) L ‖B (x - y)‖)
    ((measurable_shortK hs_pos hL_pos).comp (B.continuous.comp (subCLM (Ed d)).continuous).norm.measurable)
    (fun x y hxy => ?_)
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hbil : (1 / 4 : ℝ) * ‖x - y‖ ≤ ‖B (x - y)‖ := hB_lo (x - y)
  rw [abs_of_nonneg (shortK_nonneg hs_pos hL_pos _)]
  refine (hC_sg L hL_pos _ (by linarith)).trans ?_
  have hrp : ‖B (x - y)‖ ^ (-((d : ℝ) - 1)) ≤ (4 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1)) := by
    have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hbil (by linarith)
    rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h
    have h4 : (1 / 4 : ℝ) ^ (-((d : ℝ) - 1)) = (4 : ℝ) ^ (d - 1) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
        show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
    rwa [h4] at h
  have hexp : Real.exp (-(‖B (x - y)‖ ^ 2) / (2 * L ^ 2)) ≤
      Real.exp (-(‖x - y‖ ^ 2) / (16 * (2 * M_L) ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hML_pos : 0 < M_L := lt_of_lt_of_le hL_pos hL_le
    have hsq : (1 / 16 : ℝ) * ‖x - y‖ ^ 2 ≤ ‖B (x - y)‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
    have hLM : L ^ 2 ≤ M_L ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le 2
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ‖x - y‖, sq_nonneg L]
  calc C_sg * ‖B (x - y)‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖B (x - y)‖ ^ 2) / (2 * L ^ 2))
      ≤ C_sg * ((4 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1))) *
          Real.exp (-(‖x - y‖ ^ 2) / (16 * (2 * M_L) ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrp hC_sg_pos.le) hexp (Real.exp_pos _).le (by positivity)
    _ = (C_sg * (4 : ℝ) ^ (d - 1)) * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (16 * (2 * M_L) ^ 2))) := by ring

/-- Helper: dyadic decomposition of the directional derivative of `shortK` along `exp(s • M_op)`. -/
private lemma exp_taylor_deriv_decomp {d : ℕ} (hd : 2 ≤ d) (k_L : ℕ)
    (A M_op : Ed d →L[ℝ] Ed d) (hA_lo : ∀ v : Ed d, (7 / 8 : ℝ) * ‖v‖ ≤ ‖A v‖)
    {x y : Ed d} (hxy : x ≠ y) :
    let L : ℝ := (2 : ℝ) ^ k_L
    let shF : ℕ → Ed d → ℝ := fun j =>
      shellKVec d ((d : ℝ) - 1) ((2 * (2 : ℝ) ^ j) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ))
    (shortKDeriv ((d : ℝ) - 1) L ‖A (x - y)‖ / ‖A (x - y)‖) * inner ℝ (A (x - y)) (M_op (A (x - y))) =
      (shortKDeriv ((d : ℝ) - 1) 1 ‖A (x - y)‖ / ‖A (x - y)‖) * inner ℝ (A (x - y)) (M_op (A (x - y))) +
      ∑ j ∈ Finset.range k_L, fderiv ℝ (shF j) (A (x - y)) (M_op (A (x - y))) := by
  dsimp only
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let L : ℝ := (2 : ℝ) ^ k_L
  have hL_pos : 0 < L := by positivity
  let shF : ℕ → Ed d → ℝ := fun j =>
    shellKVec d ((d : ℝ) - 1) ((2 * (2 : ℝ) ^ j) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ))
  have hshF_cd : ∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞) (shF j) := fun j =>
    shellKVec_contDiff_infty hs_pos (Real.rpow_pos_of_pos (by positivity) _)
      (by rw [rpow_neg_two_eq_inv_sq (by positivity), rpow_neg_two_eq_inv_sq (by positivity)]
          exact inv_anti₀ (by positivity) (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]))
  let z := A (x - y)
  have hz_pos : 0 < ‖z‖ := by linarith [hA_lo (x - y), norm_pos_iff.mpr (sub_ne_zero.mpr hxy)]
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hL_d := hasDerivAt_shortK_exp hs_pos hL_pos hz_ne M_op
  have h1_d := hasDerivAt_shortK_exp hs_pos zero_lt_one hz_ne M_op
  have hE0 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • M_op) z) (M_op z) 0 := by
    simpa [zero_smul ℝ M_op, NormedSpace.exp_zero] using hasDerivAt_exp_apply M_op z 0
  have hsh_d : ∀ j : ℕ, HasDerivAt (fun s : ℝ => shF j (NormedSpace.exp (s • M_op) z))
      (fderiv ℝ (shF j) z (M_op z)) 0 := fun j => by
    have hdn : DifferentiableAt ℝ (shF j) (NormedSpace.exp ((0 : ℝ) • M_op) z) :=
      (hshF_cd j).differentiable (by simp) _
    have h := hdn.hasFDerivAt.comp_hasDerivAt 0 hE0
    have h0eq : NormedSpace.exp ((0 : ℝ) • M_op) z = z := by simp [zero_smul ℝ M_op, NormedSpace.exp_zero]
    rw [h0eq] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hsum_d : HasDerivAt (fun s : ℝ => ∑ j ∈ Finset.range k_L, shF j (NormedSpace.exp (s • M_op) z))
      (∑ j ∈ Finset.range k_L, fderiv ℝ (shF j) z (M_op z)) 0 :=
    HasDerivAt.fun_sum (u := Finset.range k_L) fun j _ => hsh_d j
  have hRHS_d := h1_d.add hsum_d
  have hfun_eq : (fun s : ℝ => shortK ((d : ℝ) - 1) L ‖NormedSpace.exp (s • M_op) z‖) =
      fun s => shortK ((d : ℝ) - 1) 1 ‖NormedSpace.exp (s • M_op) z‖ +
        ∑ j ∈ Finset.range k_L, shF j (NormedSpace.exp (s • M_op) z) := by
    funext s
    have hsz_pos : 0 < ‖NormedSpace.exp (s • M_op) z‖ := by
      have hinv : NormedSpace.exp ((-s) • M_op) (NormedSpace.exp (s • M_op) z) = z := by
        change (NormedSpace.exp ((-s) • M_op) * NormedSpace.exp (s • M_op)) z = z
        rw [← exp_add_smul M_op (-s) s, neg_add_cancel, zero_smul ℝ M_op, NormedSpace.exp_zero]; rfl
      by_contra h0; push Not at h0
      have hzero : NormedSpace.exp (s • M_op) z = 0 := norm_le_zero_iff.mp h0
      rw [hzero, map_zero] at hinv; exact hz_ne hinv.symm
    exact shortK_dyadic_decomp hs_pos k_L hsz_pos
  rw [hfun_eq] at hL_d
  exact hL_d.unique hRHS_d

/-- Helper: split `H_box(exp(t•M)∘A) - H_box(A) - t•H_box_deriv` into `biv(R1) + ∑ biv(Rsh j)` and bound `biv(R1)`. -/
private lemma H_box_exp_taylor_split (d : ℕ) (hd : 2 ≤ d)
    {c_sep ρ : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) :
    ∃ C_r1 > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (z0 : Ed d) {W t : ℝ} (k_L : ℕ) (A M_op : Ed d →L[ℝ] Ed d),
        1 ≤ W → ‖A - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 8 →
        ‖M_op‖ ≤ 1 → |t| ≤ 1 / 16 →
        let L := (2 : ℝ) ^ k_L
        let E_t := NormedSpace.exp (t • M_op)
        let shF : ℕ → Ed d → ℝ := fun j =>
          shellKVec d ((d : ℝ) - 1) ((2 * (2 : ℝ) ^ j) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ))
        let Rsh : ℕ → Ed d → Ed d → ℝ := fun j x y =>
          shF j (E_t (A (x - y))) - shF j (A (x - y)) - t * fderiv ℝ (shF j) (A (x - y)) (M_op (A (x - y)))
        |H_box d L (E_t.comp A) M pts ρ (boxSet d z0 W) -
          H_box d L A M pts ρ (boxSet d z0 W) -
          t * H_box_deriv d L A (M_op.comp A) M pts ρ (boxSet d z0 W) -
          ∑ j ∈ Finset.range k_L, bivSignedOffDiag d M pts ρ (boxSet d z0 W) (Rsh j)| ≤
          C_r1 * t ^ 2 * W ^ d := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C_abs, hC_abs_pos, hC_abs⟩ := abs_bivSignedOffDiag_gauss_rpow_le d hd hc_sep hρ (by norm_num : (0 : ℝ) < 16)
  obtain ⟨C_mt, hC_mt_pos, hC_mt⟩ := shortK_matrix_taylor d hs_pos
  obtain ⟨C_sdg, hC_sdg_pos, hC_sdg⟩ := shortK_deriv_gauss_bound ((d : ℝ) - 1) hs_pos
  refine ⟨C_abs * (C_mt * (2 : ℝ) ^ (d - 1)), by positivity, fun M pts hsep z0 {W t} k_L A M_op hW1 hA hM ht => ?_⟩
  dsimp only
  have hW_pos : 0 < W := by linarith
  let L : ℝ := (2 : ℝ) ^ k_L
  have hL_pos : 0 < L := by positivity
  let zc : Ed d := boxCenter d z0 W
  let D : Set (Ed d) := boxSet d z0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hD_fin : volume D < ⊤ := by rw [volume_boxSet_ennreal d z0 hW_pos.le]; exact ENNReal.ofReal_lt_top
  have hD_sub : D ⊆ Metric.closedBall zc ((d : ℝ) * W) := boxSet_subset_closedBall d z0 hW_pos.le
  let E_t : Ed d →L[ℝ] Ed d := NormedSpace.exp (t • M_op)
  have hA_bilip : ∀ v : Ed d, (7 / 8 : ℝ) * ‖v‖ ≤ ‖A v‖ ∧ ‖A v‖ ≤ (9 / 8 : ℝ) * ‖v‖ := fun v => by
    have hdiff : ‖A v - v‖ ≤ (1 / 8 : ℝ) * ‖v‖ := by
      have := (A - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v
      simpa using this.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
    have h1 : ‖v‖ - ‖A v‖ ≤ ‖A v - v‖ := by simpa [norm_sub_rev] using norm_sub_norm_le v (A v)
    have h2 : ‖A v‖ - ‖v‖ ≤ ‖A v - v‖ := norm_sub_norm_le (A v) v
    exact ⟨by linarith, by linarith⟩
  have hA_norm : ‖A‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
    linarith [(hA_bilip v).2, norm_nonneg v]
  have hEt_bilip : ∀ v : Ed d, (1 / 2 : ℝ) * ‖v‖ ≤ ‖E_t v‖ ∧ ‖E_t v‖ ≤ 2 * ‖v‖ := fun v => by
    have hexp_le : Real.exp (1 / 16 : ℝ) ≤ 2 := by
      have h1 := Real.exp_bound (x := (1 / 16 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith [(abs_le.mp h1).2]
    have h_op : ∀ s : ℝ, |s| ≤ 1 / 16 → ‖NormedSpace.exp (s • M_op)‖ ≤ 2 := fun s hs => by
      have h1 := norm_exp_clm_le (s • M_op)
      have hnorm : ‖s • M_op‖ ≤ 1 / 16 := by rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg M_op]
      exact h1.trans ((Real.exp_le_exp.mpr hnorm).trans hexp_le)
    have hhi : ‖E_t v‖ ≤ 2 * ‖v‖ := (E_t.le_opNorm v).trans (mul_le_mul_of_nonneg_right (h_op t ht) (norm_nonneg v))
    have hinv : NormedSpace.exp ((-t) • M_op) (E_t v) = v := by
      change (NormedSpace.exp ((-t) • M_op) * NormedSpace.exp (t • M_op)) v = v
      rw [← exp_add_smul M_op (-t) t, neg_add_cancel, zero_smul ℝ M_op, NormedSpace.exp_zero]; rfl
    have hlo : ‖v‖ ≤ 2 * ‖E_t v‖ := by
      calc ‖v‖ = ‖NormedSpace.exp ((-t) • M_op) (E_t v)‖ := by rw [hinv]
        _ ≤ ‖NormedSpace.exp ((-t) • M_op)‖ * ‖E_t v‖ := (NormedSpace.exp ((-t) • M_op)).le_opNorm _
        _ ≤ 2 * ‖E_t v‖ := mul_le_mul_of_nonneg_right (h_op (-t) (by rwa [abs_neg])) (norm_nonneg _)
    exact ⟨by linarith, hhi⟩
  -- Define the `L=1` remainder `R1` and dyadic shell remainders `Rsh j`
  let R1 : Ed d → Ed d → ℝ := fun x y =>
    if x = y then 0 else
      shortK ((d : ℝ) - 1) 1 ‖E_t (A (x - y))‖ - shortK ((d : ℝ) - 1) 1 ‖A (x - y)‖ -
        t * ((shortKDeriv ((d : ℝ) - 1) 1 ‖A (x - y)‖ / ‖A (x - y)‖) * inner ℝ (A (x - y)) (M_op (A (x - y))))
  let shF : ℕ → Ed d → ℝ := fun j =>
    shellKVec d ((d : ℝ) - 1) ((2 * (2 : ℝ) ^ j) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ))
  let Rsh : ℕ → Ed d → Ed d → ℝ := fun j x y =>
    shF j (E_t (A (x - y))) - shF j (A (x - y)) - t * fderiv ℝ (shF j) (A (x - y)) (M_op (A (x - y)))
  have hshF_cd : ∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞) (shF j) := fun j =>
    shellKVec_contDiff_infty hs_pos (Real.rpow_pos_of_pos (by positivity) _)
      (by rw [rpow_neg_two_eq_inv_sq (by positivity), rpow_neg_two_eq_inv_sq (by positivity)]
          exact inv_anti₀ (by positivity) (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]))
  have hRsh_cd : ∀ j : ℕ, ContDiff ℝ 4 (Function.uncurry (Rsh j)) := fun j => by
    let L_clm : (Ed d × Ed d) →L[ℝ] Ed d := A.comp (subCLM (Ed d))
    have hvec : ContDiff ℝ 4 (fun w => shF j (E_t w) - shF j w - t * fderiv ℝ (shF j) w (M_op w)) :=
      (((hshF_cd j).comp E_t.contDiff).sub (hshF_cd j) |>.sub
        (contDiff_const.mul (((hshF_cd j).fderiv_right
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).clm_apply M_op.contDiff))).of_le
        (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    exact hvec.comp L_clm.contDiff
  -- Pointwise dyadic identity for the derivative term at `x ≠ y`
  have hderiv_decomp : ∀ x y : Ed d, x ≠ y →
      (shortKDeriv ((d : ℝ) - 1) L ‖A (x - y)‖ / ‖A (x - y)‖) * inner ℝ (A (x - y)) (M_op (A (x - y))) =
        (shortKDeriv ((d : ℝ) - 1) 1 ‖A (x - y)‖ / ‖A (x - y)‖) * inner ℝ (A (x - y)) (M_op (A (x - y))) +
        ∑ j ∈ Finset.range k_L, fderiv ℝ (shF j) (A (x - y)) (M_op (A (x - y))) :=
    fun _ _ hxy => exp_taylor_deriv_decomp hd k_L A M_op (fun v => (hA_bilip v).1) hxy
  -- Integrability helper for `shortK` / `shortKDeriv` kernels on `D`
  have hsh_m : ∀ {L' : ℝ}, 0 < L' → Measurable (shortK ((d : ℝ) - 1) L') := fun hL' => measurable_shortK hs_pos hL'
  have hmk_int : ∀ (f : Ed d → Ed d → ℝ) (B_bd : ℝ), 0 ≤ B_bd →
      Measurable (Function.uncurry f) →
      (∀ x y : Ed d, x ≠ y → |f x y| ≤ B_bd *
        (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (16 * (max L 1) ^ 2)))) →
      (∀ x ∈ D, IntegrableOn (f x) D volume) ∧
      (∀ y ∈ D, IntegrableOn (fun x => f x y) D volume) ∧
      IntegrableOn (fun x => ∫ y in D, f x y) D volume := fun f B_bd hB hm hbd =>
    box_gauss_rpow_int_triple hd z0 hW_pos (lt_of_lt_of_le zero_lt_one (le_max_right L 1)) hB f hm hbd
  have hcont_int : ∀ (f : Ed d → Ed d → ℝ), Continuous (Function.uncurry f) →
      (∀ x ∈ D, IntegrableOn (f x) D volume) ∧
      (∀ y ∈ D, IntegrableOn (fun x => f x y) D volume) ∧
      IntegrableOn (fun x => ∫ y in D, f x y) D volume := fun f hf => by
    obtain ⟨B0, hB0⟩ := ((isCompact_closedBall zc ((d : ℝ) * W)).prod
      (isCompact_closedBall zc ((d : ℝ) * W))).exists_bound_of_continuousOn hf.continuousOn
    refine ⟨fun x hx => IntegrableOn.of_bound hD_fin (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (max B0 0) (by filter_upwards [ae_restrict_mem hDm] with y hy
                       exact (hB0 (x, y) ⟨hD_sub hx, hD_sub hy⟩).trans (le_max_left _ _)),
      fun y hy => IntegrableOn.of_bound hD_fin (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (max B0 0) (by filter_upwards [ae_restrict_mem hDm] with x hx
                       exact (hB0 (x, y) ⟨hD_sub hx, hD_sub hy⟩).trans (le_max_left _ _)), ?_⟩
    have hprod : IntegrableOn (Function.uncurry f) (D ×ˢ D) (volume.prod volume) :=
      IntegrableOn.of_bound (by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hD_fin hD_fin)
        hf.aestronglyMeasurable (max B0 0)
        (by filter_upwards [ae_restrict_mem (hDm.prod hDm)] with p hp
            exact (hB0 p ⟨hD_sub hp.1, hD_sub hp.2⟩).trans (le_max_left _ _))
    rw [IntegrableOn, ← Measure.prod_restrict] at hprod; exact hprod.integral_prod_left
  -- Helper: measurable `derivKer L'`
  let derivKer : ℝ → Ed d → Ed d → ℝ := fun L' x y =>
    if x = y then 0 else
      (shortKDeriv ((d : ℝ) - 1) L' ‖A (x - y)‖ / ‖A (x - y)‖) * inner ℝ (A (x - y)) (M_op (A (x - y)))
  have hderivKer_meas : ∀ {L' : ℝ}, 0 < L' → Measurable (Function.uncurry (derivKer L')) := fun {L'} hL' => by
    have hcont : ContinuousOn (shortKDeriv ((d : ℝ) - 1) L') (Ioi 0) :=
      fun r hr => (hasDerivAt_shortKDeriv hs_pos hL' hr).continuousAt.continuousWithinAt
    have hind_m : Measurable (Set.indicator (Ioi 0) (shortKDeriv ((d : ℝ) - 1) L')) := by
      have hp := ContinuousOn.measurable_piecewise (s := Ioi (0 : ℝ)) hcont (continuousOn_const (c := (0 : ℝ))) measurableSet_Ioi
      have heq : Set.indicator (Ioi 0) (shortKDeriv ((d : ℝ) - 1) L') = (Ioi 0).piecewise (shortKDeriv ((d : ℝ) - 1) L') 0 := by
        funext r; by_cases hr : r ∈ Ioi (0 : ℝ) <;> simp [Set.indicator, Set.piecewise, hr]
      rwa [heq]
    have heq : Function.uncurry (derivKer L') = fun p : Ed d × Ed d =>
        if p.1 = p.2 then 0 else
          (Set.indicator (Ioi 0) (shortKDeriv ((d : ℝ) - 1) L') ‖A (p.1 - p.2)‖ / ‖A (p.1 - p.2)‖) *
            inner ℝ (A (p.1 - p.2)) (M_op (A (p.1 - p.2))) := by
      funext ⟨x, y⟩; by_cases hxy : x = y
      · simp only [Function.uncurry, derivKer, hxy, ↓reduceIte]
      · have hr : 0 < ‖A (x - y)‖ := by linarith [(hA_bilip (x - y)).1, norm_pos_iff.mpr (sub_ne_zero.mpr hxy)]
        simp only [Function.uncurry, derivKer, hxy, ↓reduceIte,
          Set.indicator_of_mem (show ‖A (x - y)‖ ∈ Ioi (0 : ℝ) from hr)]
    rw [heq]
    have hA_cont : Continuous (fun p : Ed d × Ed d => A (p.1 - p.2)) := A.continuous.comp (subCLM (Ed d)).continuous
    exact measurable_const.ite (measurableSet_eq_fun measurable_fst measurable_snd)
      (((hind_m.comp hA_cont.norm.measurable).div hA_cont.norm.measurable).mul
        (hA_cont.inner (M_op.continuous.comp hA_cont)).measurable)
  -- Pointwise Gaussian-rpow bound for `R1`
  have hR1_pt : ∀ x y : Ed d, x ≠ y → |R1 x y| ≤ (C_mt * (2 : ℝ) ^ (d - 1) * t ^ 2) *
      (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (16 * 1 ^ 2))) := fun x y hxy => by
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hbil : (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖A (x - y)‖ := by linarith [(hA_bilip (x - y)).1]
    have hz_ne : A (x - y) ≠ 0 := norm_pos_iff.mp (by linarith)
    dsimp [R1]; simp only [hxy, ↓reduceIte]
    have hmt := hC_mt zero_lt_one (A (x - y)) hz_ne M_op hM t (ht.trans (by norm_num))
    rw [mul_assoc] at hmt
    refine hmt.trans ?_
    have hrp : ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1)) := by
      have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hbil (by linarith)
      rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h
      have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
          show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
      rwa [h2] at h
    have hexp : Real.exp (-(‖A (x - y)‖ ^ 2) / (4 * 1 ^ 2)) ≤ Real.exp (-(‖x - y‖ ^ 2) / (16 * 1 ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ ‖A (x - y)‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc C_mt * t ^ 2 * ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖A (x - y)‖ ^ 2) / (4 * 1 ^ 2))
        ≤ C_mt * t ^ 2 * ((2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖x - y‖ ^ 2) / (16 * 1 ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrp (by positivity)) hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  -- Integrability of the 3 global kernels (`H_box (E_t ∘ A)`, `H_box A`, `H_box_deriv`) + `R1` + `Rsh j`
  have hk_Et_i := shortK_bilip_int_triple hd z0 hW_pos hL_pos (le_max_left L 1) (E_t.comp A)
    (fun v => by change (1 / 4 : ℝ) * ‖v‖ ≤ ‖E_t (A v)‖; linarith [(hEt_bilip (A v)).1, (hA_bilip v).1, norm_nonneg v])
  have hk_A_i := shortK_bilip_int_triple hd z0 hW_pos hL_pos (le_max_left L 1) A
    (fun v => by linarith [(hA_bilip v).1, norm_nonneg v])
  have hk_D_i := hmk_int (derivKer L) (C_sdg * (2 : ℝ) ^ (d - 1)) (by positivity) (hderivKer_meas hL_pos)
    (fun x y hxy => by
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hbil : (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖A (x - y)‖ := by linarith [(hA_bilip (x - y)).1]
      have hr_pos : 0 < ‖A (x - y)‖ := by linarith
      dsimp [derivKer]; simp only [hxy, ↓reduceIte]
      have hinner : |inner ℝ (A (x - y)) (M_op (A (x - y)))| ≤ ‖A (x - y)‖ ^ 2 := by
        calc |inner ℝ (A (x - y)) (M_op (A (x - y)))|
            ≤ ‖A (x - y)‖ * ‖M_op (A (x - y))‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖A (x - y)‖ * (1 * ‖A (x - y)‖) :=
              mul_le_mul_of_nonneg_left ((M_op.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) (norm_nonneg _)
          _ = ‖A (x - y)‖ ^ 2 := by ring
      have hsd : |‖A (x - y)‖ * shortKDeriv ((d : ℝ) - 1) L ‖A (x - y)‖| ≤
          C_sdg * ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * L ^ 2)) := by
        rw [← (hasDerivAt_shortK hs_pos hL_pos hr_pos).deriv]; exact hC_sdg L hL_pos ‖A (x - y)‖ hr_pos
      have hrp : ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1)) := by
        have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hbil (by linarith)
        rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h
        have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
        rwa [h2] at h
      have hexp : Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * L ^ 2)) ≤ Real.exp (-(‖x - y‖ ^ 2) / (16 * (max L 1) ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ ‖A (x - y)‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
        have hLmax : L ^ 2 ≤ (max L 1) ^ 2 := pow_le_pow_left₀ hL_pos.le (le_max_left _ _) 2
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ‖x - y‖, sq_nonneg L]
      calc |(shortKDeriv ((d : ℝ) - 1) L ‖A (x - y)‖ / ‖A (x - y)‖) * inner ℝ (A (x - y)) (M_op (A (x - y)))|
          = (|‖A (x - y)‖ * shortKDeriv ((d : ℝ) - 1) L ‖A (x - y)‖| / ‖A (x - y)‖ ^ 2) *
              |inner ℝ (A (x - y)) (M_op (A (x - y)))| := by
            rw [abs_mul, abs_div, abs_mul, abs_of_pos hr_pos]; field_simp [hr_pos.ne']
        _ ≤ ((C_sdg * ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * L ^ 2))) /
              ‖A (x - y)‖ ^ 2) * ‖A (x - y)‖ ^ 2 :=
            mul_le_mul (div_le_div_of_nonneg_right hsd (sq_nonneg _)) hinner (abs_nonneg _) (by positivity)
        _ = C_sdg * ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * L ^ 2)) := by
            field_simp [hr_pos.ne']
        _ ≤ C_sdg * ((2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖x - y‖ ^ 2) / (16 * (max L 1) ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrp hC_sdg_pos.le) hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by ring)
  have hR1_m : Measurable (Function.uncurry R1) := by
    have heq : Function.uncurry R1 = fun p : Ed d × Ed d =>
        if p.1 = p.2 then 0 else
          shortK ((d : ℝ) - 1) 1 ‖(E_t.comp A) (p.1 - p.2)‖ - shortK ((d : ℝ) - 1) 1 ‖A (p.1 - p.2)‖ -
            t * Function.uncurry (derivKer 1) p := by
      funext ⟨x, y⟩; by_cases hxy : x = y
      · simp [Function.uncurry, R1, hxy]
      · simp [Function.uncurry, R1, derivKer, hxy]
    rw [heq]
    exact measurable_const.ite (measurableSet_eq_fun measurable_fst measurable_snd)
      ((((hsh_m zero_lt_one).comp ((E_t.comp A).continuous.comp (subCLM (Ed d)).continuous).norm.measurable).sub
        ((hsh_m zero_lt_one).comp (A.continuous.comp (subCLM (Ed d)).continuous).norm.measurable)).sub
        (measurable_const.mul (hderivKer_meas zero_lt_one)))
  have hR1_i := hmk_int R1 (C_mt * (2 : ℝ) ^ (d - 1) * t ^ 2) (by positivity) hR1_m (fun x y hxy => by
    refine (hR1_pt x y hxy).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity))
    refine Real.exp_le_exp.mpr ?_
    have h1m : (1 : ℝ) ^ 2 ≤ (max L 1) ^ 2 := pow_le_pow_left₀ zero_le_one (le_max_right _ _) 2
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ‖x - y‖])
  have hc_Rsh := fun j => hcont_int (Rsh j) (hRsh_cd j).continuous
  have hc_Rsum := hcont_int (fun x y => ∑ j ∈ Finset.range k_L, Rsh j x y)
    (continuous_finset_sum_aux (fun j => (hRsh_cd j).continuous) (Finset.range k_L))
  -- Split `H_box (E_t ∘ A) - H_box A - t * H_box_deriv = biv(R1) + ∑_{j < k_L} biv(Rsh j)`!
  have hsplit_biv : H_box d L (E_t.comp A) M pts ρ D - H_box d L A M pts ρ D -
      t * H_box_deriv d L A (M_op.comp A) M pts ρ D =
      bivSignedOffDiag d M pts ρ D R1 + ∑ j ∈ Finset.range k_L, bivSignedOffDiag d M pts ρ D (Rsh j) := by
    have hinj : ∀ p q : Fin M, pts p ∈ D → pts q ∈ D → p ≠ q → pts p ≠ pts q := fun p q _ _ hpq h => by
      have := hsep p q hpq; rw [h, sub_self, norm_zero] at this; linarith
    let kEt : Ed d → Ed d → ℝ := fun x y => shortK ((d : ℝ) - 1) L ‖(E_t.comp A) (x - y)‖
    let kA : Ed d → Ed d → ℝ := fun x y => shortK ((d : ℝ) - 1) L ‖A (x - y)‖
    let kD : Ed d → Ed d → ℝ := derivKer L
    have hdiff1 : bivSignedOffDiag d M pts ρ D (fun x y => kEt x y - kA x y) =
        bivSignedOffDiag d M pts ρ D kEt - bivSignedOffDiag d M pts ρ D kA :=
      bivSignedOffDiag_sub (M := M) (pts := pts) (ρ := ρ)
        hk_Et_i.1 hk_A_i.1 hk_Et_i.2.1 hk_A_i.2.1 hk_Et_i.2.2 hk_A_i.2.2 hDm
    have hsc : bivSignedOffDiag d M pts ρ D (fun x y => t * kD x y) =
        t * bivSignedOffDiag d M pts ρ D kD :=
      bivSignedOffDiag_smul (M := M) (pts := pts) (ρ := ρ) (S := D) t kD
    have hdiff2 : bivSignedOffDiag d M pts ρ D (fun x y => (kEt x y - kA x y) - t * kD x y) =
        bivSignedOffDiag d M pts ρ D (fun x y => kEt x y - kA x y) -
        bivSignedOffDiag d M pts ρ D (fun x y => t * kD x y) :=
      bivSignedOffDiag_sub (M := M) (pts := pts) (ρ := ρ)
        (fun x hx => (hk_Et_i.1 x hx).sub (hk_A_i.1 x hx)) (fun x hx => (hk_D_i.1 x hx).const_mul t)
        (fun y hy => (hk_Et_i.2.1 y hy).sub (hk_A_i.2.1 y hy)) (fun y hy => (hk_D_i.2.1 y hy).const_mul t)
        (by
          have heq : (fun x => ∫ y in D, (kEt x y - kA x y)) =ᵐ[volume.restrict D]
              fun x => (∫ y in D, kEt x y) - ∫ y in D, kA x y := by
            filter_upwards [ae_restrict_mem hDm] with x hx; exact integral_sub (hk_Et_i.1 x hx) (hk_A_i.1 x hx)
          exact (hk_Et_i.2.2.sub hk_A_i.2.2).congr heq.symm)
        (by have h := hk_D_i.2.2.const_mul t; simpa only [IntegrableOn, kD, integral_const_mul] using h) hDm
    have hcongr : bivSignedOffDiag d M pts ρ D (fun x y => (kEt x y - kA x y) - t * kD x y) =
        bivSignedOffDiag d M pts ρ D (fun x y => R1 x y + ∑ j ∈ Finset.range k_L, Rsh j x y) :=
      bivSignedOffDiag_congr (d := d) (M := M) (pts := pts) (ρ := ρ) (S := D)
        (by omega) hDm (fun x _ y _ hxy => by
          have hr1 : 0 < ‖A (x - y)‖ := by linarith [(hA_bilip (x - y)).1, norm_pos_iff.mpr (sub_ne_zero.mpr hxy)]
          have hr2 : 0 < ‖E_t (A (x - y))‖ := by linarith [(hEt_bilip (A (x - y))).1]
          have hd1 := shortK_dyadic_decomp hs_pos k_L hr2
          have hd2 := shortK_dyadic_decomp hs_pos k_L hr1
          have hd3 := hderiv_decomp x y hxy
          dsimp only [kEt, kA, kD, derivKer, R1, Rsh, shF]
          simp only [hxy, ↓reduceIte, ContinuousLinearMap.comp_apply]
          rw [hd1, hd2, hd3, mul_add, Finset.mul_sum]
          simp only [Finset.sum_sub_distrib, shellKVec]; ring) hinj
    have hadd : bivSignedOffDiag d M pts ρ D (fun x y => R1 x y + ∑ j ∈ Finset.range k_L, Rsh j x y) =
        bivSignedOffDiag d M pts ρ D R1 +
        bivSignedOffDiag d M pts ρ D (fun x y => ∑ j ∈ Finset.range k_L, Rsh j x y) :=
      bivSignedOffDiag_add hR1_i.1 hc_Rsum.1 hR1_i.2.1 hc_Rsum.2.1 hR1_i.2.2 hc_Rsum.2.2 hDm
    have hsum : bivSignedOffDiag d M pts ρ D (fun x y => ∑ j ∈ Finset.range k_L, Rsh j x y) =
        ∑ j ∈ Finset.range k_L, bivSignedOffDiag d M pts ρ D (Rsh j) :=
      bivSignedOffDiag_finset_sum (Finset.range k_L) Rsh hDm
        (fun j _ => (hc_Rsh j).1) (fun j _ => (hc_Rsh j).2.1) (fun j _ => (hc_Rsh j).2.2)
    have hH_eq : H_box d L (E_t.comp A) M pts ρ D - H_box d L A M pts ρ D -
        t * H_box_deriv d L A (M_op.comp A) M pts ρ D =
        bivSignedOffDiag d M pts ρ D kEt - bivSignedOffDiag d M pts ρ D kA -
        t * bivSignedOffDiag d M pts ρ D kD := by
      rfl
    linarith [hH_eq, hdiff1, hsc, hdiff2, hcongr, hadd, hsum]
  -- Bound `biv(R1)`
  have hR1_bd : |bivSignedOffDiag d M pts ρ D R1| ≤ C_abs * (C_mt * (2 : ℝ) ^ (d - 1)) * t ^ 2 * W ^ d := by
    have habs := hC_abs M pts hsep z0 W 1 (C_mt * (2 : ℝ) ^ (d - 1) * t ^ 2) hW1 le_rfl (by positivity) D hDm Subset.rfl R1
      (fun x _ => (hR1_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (fun y _ => (hR1_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (fun x _ y _ hxy => (hR1_pt x y hxy).trans_eq (by ring))
    linarith [show C_abs * (C_mt * (2 : ℝ) ^ (d - 1) * t ^ 2) * W ^ d * 1 =
      C_abs * (C_mt * (2 : ℝ) ^ (d - 1)) * t ^ 2 * W ^ d by ring]
  have hrew : H_box d L (E_t.comp A) M pts ρ D - H_box d L A M pts ρ D -
      t * H_box_deriv d L A (M_op.comp A) M pts ρ D -
      ∑ j ∈ Finset.range k_L, bivSignedOffDiag d M pts ρ D (Rsh j) =
      bivSignedOffDiag d M pts ρ D R1 := by linarith [hsplit_biv]
  rw [hrew]; exact hR1_bd

/-- Second-order exponential matrix Taylor bound for `H_box` at dyadic scale `L = 2^k_L`,
with ZERO `L` growth (`O(t^2 W^d)`). -/
theorem H_box_exp_taylor (d : ℕ) (hd : 2 ≤ d)
    {c_sep ρ C12 : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hC12 : 0 < C12) :
    ∃ C_tay > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (z0 : Ed d) {W t : ℝ} (k_L : ℕ) (A M_op : Ed d →L[ℝ] Ed d),
        1 ≤ W → (d : ℝ) * W ≤ R_max → ‖boxCenter d z0 W‖ + 6 * ((d : ℝ) * W) ≤ R_dom →
        ‖A - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 8 →
        ‖M_op‖ ≤ 1 → |t| ≤ 1 / 16 →
        |H_box d ((2 : ℝ) ^ k_L) ((NormedSpace.exp (t • M_op)).comp A) M pts ρ (boxSet d z0 W) -
          H_box d ((2 : ℝ) ^ k_L) A M pts ρ (boxSet d z0 W) -
          t * H_box_deriv d ((2 : ℝ) ^ k_L) A (M_op.comp A) M pts ρ (boxSet d z0 W)| ≤
          C_tay * t ^ 2 * W ^ d := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C_r1, hC_r1_pos, hC_r1⟩ := H_box_exp_taylor_split d hd hc_sep hρ
  obtain ⟨C_dec, hC_dec_pos, hC_dec⟩ := biv_decay_kernel_bound d hd (2 * d) hc_sep hρ hC12 (by norm_num : (0 : ℝ) < 256)
  obtain ⟨C_sht, hC_sht_pos, hC_sht⟩ := shellKVec_exp_taylor_iteratedFDeriv d hd
  let C_tay : ℝ := C_r1 + C_dec * (256 * C_sht) * (d : ℝ) ^ d * 22
  refine ⟨C_tay, by positivity, fun M pts hsep R_dom R_max hR_max hC z0 {W t} k_L A M_op hW1 hdW hdom hA hM ht => ?_⟩
  have hW_pos : 0 < W := by linarith
  let L : ℝ := (2 : ℝ) ^ k_L
  let zc : Ed d := boxCenter d z0 W
  let D : Set (Ed d) := boxSet d z0 W
  have hD_sub : D ⊆ Metric.closedBall zc ((d : ℝ) * W) := boxSet_subset_closedBall d z0 hW_pos.le
  have hD_poly : D = PolyRegion d (2 * d) (boxNormals d) (boxOffsets d z0 W) (boxClosed d) :=
    boxSet_eq_polyRegion d z0 W
  let E_t : Ed d →L[ℝ] Ed d := NormedSpace.exp (t • M_op)
  have hA_bilip : ∀ v : Ed d, (7 / 8 : ℝ) * ‖v‖ ≤ ‖A v‖ ∧ ‖A v‖ ≤ (9 / 8 : ℝ) * ‖v‖ := fun v => by
    have hdiff : ‖A v - v‖ ≤ (1 / 8 : ℝ) * ‖v‖ := by
      have := (A - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v
      simpa using this.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
    have h1 : ‖v‖ - ‖A v‖ ≤ ‖A v - v‖ := by simpa [norm_sub_rev] using norm_sub_norm_le v (A v)
    have h2 : ‖A v‖ - ‖v‖ ≤ ‖A v - v‖ := norm_sub_norm_le (A v) v
    exact ⟨by linarith, by linarith⟩
  have hA_norm : ‖A‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
    linarith [(hA_bilip v).2, norm_nonneg v]
  let shF : ℕ → Ed d → ℝ := fun j =>
    shellKVec d ((d : ℝ) - 1) ((2 * (2 : ℝ) ^ j) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ))
  let Rsh : ℕ → Ed d → Ed d → ℝ := fun j x y =>
    shF j (E_t (A (x - y))) - shF j (A (x - y)) - t * fderiv ℝ (shF j) (A (x - y)) (M_op (A (x - y)))
  have hshF_cd : ∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞) (shF j) := fun j =>
    shellKVec_contDiff_infty hs_pos (Real.rpow_pos_of_pos (by positivity) _)
      (by rw [rpow_neg_two_eq_inv_sq (by positivity), rpow_neg_two_eq_inv_sq (by positivity)]
          exact inv_anti₀ (by positivity) (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]))
  have hRsh_cd : ∀ j : ℕ, ContDiff ℝ 4 (Function.uncurry (Rsh j)) := fun j => by
    let L_clm : (Ed d × Ed d) →L[ℝ] Ed d := A.comp (subCLM (Ed d))
    have hvec : ContDiff ℝ 4 (fun w => shF j (E_t w) - shF j w - t * fderiv ℝ (shF j) w (M_op w)) :=
      (((hshF_cd j).comp E_t.contDiff).sub (hshF_cd j) |>.sub
        (contDiff_const.mul (((hshF_cd j).fderiv_right
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).clm_apply M_op.contDiff))).of_le
        (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    exact hvec.comp L_clm.contDiff
  have hR1_bd := hC_r1 M pts hsep z0 k_L A M_op hW1 hA hM ht
  dsimp only at hR1_bd
  -- Bound each `biv(Rsh j)` using `Rsh_bilip_deriv_bound` + `biv_decay_kernel_bound`
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpref_nn : 0 ≤ C_dec * (256 * C_sht) * (d : ℝ) ^ d * t ^ 2 * W ^ d :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_dec_pos.le (mul_nonneg (by norm_num) hC_sht_pos.le))
      (pow_nonneg hd_pos.le d)) (sq_nonneg t)) (pow_nonneg hW_pos.le d)
  have hRsh_bd : ∀ j : ℕ, |bivSignedOffDiag d M pts ρ D (Rsh j)| ≤
      C_dec * (256 * C_sht) * (d : ℝ) ^ d * t ^ 2 * W ^ d *
        (((2 : ℝ) ^ j)⁻¹ * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 + ((2 : ℝ) ^ j)⁻¹) := fun j => by
    let Tj : ℝ := (2 : ℝ) ^ j
    have hTj_pos : 0 < Tj := by positivity
    have hTj1 : 1 ≤ Tj := one_le_pow₀ (by norm_num)
    have hderiv := Rsh_bilip_deriv_bound hd hC_sht_pos hTj_pos
      (fun v => (hA_bilip v).1) hA_norm (hC_sht Tj hTj_pos M_op hM ht)
    have hdW1 : 1 ≤ (d : ℝ) * W := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    have hMg_nn : 0 ≤ 256 * C_sht * t ^ 2 * Tj ^ (-((d : ℝ) - 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_sht_pos.le) (sq_nonneg t)) (Real.rpow_nonneg hTj_pos.le _)
    have hbiv := hC_dec M pts hsep R_dom R_max hR_max hC (boxNormals d) (norm_boxNormals d)
      (boxOffsets d z0 W) (boxClosed d) zc Tj ((d : ℝ) * W) (256 * C_sht * t ^ 2 * Tj ^ (-((d : ℝ) - 1)))
      hTj1 hdW1 hdW hdom hMg_nn
      (by rw [← hD_poly]; exact hD_sub) (Rsh j) (hRsh_cd j) hderiv
    rw [← hD_poly] at hbiv
    have hT1 : Tj ^ (-((d : ℝ) - 1)) * Tj ^ (d - 2) = Tj⁻¹ := by
      rw [Real.rpow_neg hTj_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast,
        show d - 1 = (d - 2) + 1 by omega, pow_succ]
      field_simp [hTj_pos.ne']
    have hT2 : Tj ^ (-((d : ℝ) - 1)) ≤ Tj⁻¹ := by
      rw [Real.rpow_neg hTj_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
      exact inv_anti₀ hTj_pos (le_self_pow₀ hTj1 (by omega))
    calc |bivSignedOffDiag d M pts ρ D (Rsh j)|
        ≤ C_dec * ((256 * C_sht * t ^ 2 * Tj ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ d * Tj ^ (d - 2) * (Real.log (2 * Tj)) ^ 2 +
            (256 * C_sht * t ^ 2 * Tj ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ d) := hbiv
      _ = C_dec * (256 * C_sht) * (d : ℝ) ^ d * t ^ 2 * W ^ d *
            ((Tj ^ (-((d : ℝ) - 1)) * Tj ^ (d - 2)) * (Real.log (2 * Tj)) ^ 2 + Tj ^ (-((d : ℝ) - 1))) := by
          rw [mul_pow]; ring
      _ ≤ C_dec * (256 * C_sht) * (d : ℝ) ^ d * t ^ 2 * W ^ d * (Tj⁻¹ * (Real.log (2 * Tj)) ^ 2 + Tj⁻¹) := by
          rw [hT1]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hT2) hpref_nn
  have hsum_geom : ∑ j ∈ Finset.range k_L, (((2 : ℝ) ^ j)⁻¹ * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 + ((2 : ℝ) ^ j)⁻¹) ≤ 22 := by
    rw [Finset.sum_add_distrib]
    have h1 := sum_dyadic_log_sq_le k_L
    have h2 : ∑ j ∈ Finset.range k_L, ((2 : ℝ) ^ j)⁻¹ ≤ 2 := by
      simp_rw [← inv_pow, ← one_div]
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hdiv : ((1 / 2 : ℝ) ^ k_L - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k_L) := by ring
      rw [hdiv]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k_L]
    linarith
  have hsum_Rsh : |∑ j ∈ Finset.range k_L, bivSignedOffDiag d M pts ρ D (Rsh j)| ≤
      C_dec * (256 * C_sht) * (d : ℝ) ^ d * 22 * t ^ 2 * W ^ d := by
    calc |∑ j ∈ Finset.range k_L, bivSignedOffDiag d M pts ρ D (Rsh j)|
        ≤ ∑ j ∈ Finset.range k_L, |bivSignedOffDiag d M pts ρ D (Rsh j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k_L, C_dec * (256 * C_sht) * (d : ℝ) ^ d * t ^ 2 * W ^ d *
            (((2 : ℝ) ^ j)⁻¹ * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 + ((2 : ℝ) ^ j)⁻¹) :=
          Finset.sum_le_sum fun j _ => hRsh_bd j
      _ = C_dec * (256 * C_sht) * (d : ℝ) ^ d * t ^ 2 * W ^ d *
            ∑ j ∈ Finset.range k_L, (((2 : ℝ) ^ j)⁻¹ * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 + ((2 : ℝ) ^ j)⁻¹) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_dec * (256 * C_sht) * (d : ℝ) ^ d * t ^ 2 * W ^ d * 22 := mul_le_mul_of_nonneg_left hsum_geom hpref_nn
      _ = _ := by ring
  have hdecomp : H_box d L (E_t.comp A) M pts ρ D - H_box d L A M pts ρ D -
      t * H_box_deriv d L A (M_op.comp A) M pts ρ D =
      (H_box d L (E_t.comp A) M pts ρ D - H_box d L A M pts ρ D -
        t * H_box_deriv d L A (M_op.comp A) M pts ρ D -
        ∑ j ∈ Finset.range k_L, bivSignedOffDiag d M pts ρ D (Rsh j)) +
      ∑ j ∈ Finset.range k_L, bivSignedOffDiag d M pts ρ D (Rsh j) := by ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  have hsum_le := add_le_add hR1_bd hsum_Rsh
  dsimp only [C_tay]; linarith only [hsum_le, show (C_r1 + C_dec * (256 * C_sht) * (d : ℝ) ^ d * 22) * t ^ 2 * W ^ d =
    C_r1 * t ^ 2 * W ^ d + C_dec * (256 * C_sht) * (d : ℝ) ^ d * 22 * t ^ 2 * W ^ d by ring]

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergyTaylor
