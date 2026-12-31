import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Functionals
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound01
-- SPDX-License-Identifier: Apache-2.0

/-! ### Directions -/

/-! Smooth compactly supported probes, including all the mixed derivative
requirements appearing in the task. -/

noncomputable section
namespace WattSum.Probe
open Finset
open scoped ContDiff

abbrev Space := ℝ × ℝ × ℝ

def along (v : Space) (f : Space → ℂ) : ℕ → Space → ℂ
  | 0 => f
  | j+1 => fun x => fderiv ℝ (along v f j) x v

variable {f : Space → ℂ} {ψ : ℝ → ℂ}

lemma smooth_along (hf : ContDiff ℝ ∞ f) (v : Space) (j : ℕ) :
    ContDiff ℝ ∞ (along v f j) := by
  induction j with
  | zero => exact hf
  | succ n ih =>
    exact (ih.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const

lemma compact_along (hf : HasCompactSupport f) (v : Space) (j : ℕ) :
    HasCompactSupport (along v f j) := by
  induction j with
  | zero => exact hf
  | succ n ih =>
    exact (ih.fderiv ℝ).comp_left (g:=fun T : Space →L[ℝ] ℂ => T v) rfl

lemma along_slice (hf : ContDiff ℝ ∞ f) {v : Space} {l : ℝ → Space}
    (hl : ∀ x, HasDerivAt l v x) (j : ℕ) (x : ℝ) :
    along v f j (l x) = iteratedDeriv j (fun t => f (l t)) x := by
  induction j generalizing x with
  | zero => rw [iteratedDeriv_zero,along]
  | succ j ih =>
    rw [iteratedDeriv_succ,←funext ih]
    have hh := ((smooth_along hf v j).differentiable (by simp) (l x)).hasFDerivAt
    exact (hh.comp_hasDerivAt x (hl x)).deriv.symm

def stepZ (f : Space → ℂ) (j : ℕ) (p : Space) :=
  iteratedDeriv j (fun z => f (p.1,p.2.1,z)) p.2.2

def stepY (f : Space → ℂ) (i j : ℕ) (p : Space) :=
  iteratedDeriv i (fun y => stepZ f j (p.1,y,p.2.2)) p.2.1

def stepX (f : Space → ℂ) (h i j : ℕ) (p : Space) :=
  iteratedDeriv h (fun x => stepY f i j (x,p.2.1,p.2.2)) p.1

lemma stepZ_eq (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    stepZ f j = along (0,0,1) f j := by
  funext p
  exact (along_slice hf (l:=fun z => (p.1,p.2.1,z))
    (fun x => (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id x)))
    j p.2.2).symm

lemma smoothZ (hf : ContDiff ℝ ∞ f) (j : ℕ) : ContDiff ℝ ∞ (stepZ f j) :=
  (stepZ_eq hf j).symm ▸ smooth_along hf _ _

lemma stepY_eq (hf : ContDiff ℝ ∞ f) (i j : ℕ) :
    stepY f i j = along (0,1,0) (stepZ f j) i := by
  funext p
  exact (along_slice (smoothZ hf j) (l:=fun y => (p.1,y,p.2.2))
    (fun x => (hasDerivAt_const _ _).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const _ _)))
    i p.2.1).symm

lemma smoothY (hf : ContDiff ℝ ∞ f) (i j : ℕ) : ContDiff ℝ ∞ (stepY f i j) := by
  rw [stepY_eq hf]
  exact smooth_along (smoothZ hf j) _ _

lemma stepX_eq (hf : ContDiff ℝ ∞ f) (h i j : ℕ) :
    stepX f h i j = along (1,0,0) (stepY f i j) h := by
  funext p
  exact (along_slice (smoothY hf i j) (l:=fun x => (x,p.2.1,p.2.2))
    (fun x => (hasDerivAt_id x).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)))
    h p.1).symm

lemma smoothX (hf : ContDiff ℝ ∞ f) (h i j : ℕ) : ContDiff ℝ ∞ (stepX f h i j) := by
  rw [stepX_eq hf]
  exact smooth_along (smoothY hf i j) _ _

lemma compactX (hf : ContDiff ℝ ∞ f) (hh : HasCompactSupport f) (h i j : ℕ) :
    HasCompactSupport (stepX f h i j) := by
  rw [stepX_eq hf,stepY_eq hf,stepZ_eq hf]
  exact compact_along (compact_along (compact_along hh _ _) _ _) _ _

lemma compact_bound {E : Type*} [TopologicalSpace E] {g : E → ℂ}
    (hc : HasCompactSupport g) (hg : Continuous g) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max 1 B,one_pos.trans_le (le_max_left ..),fun x => ?_⟩
  by_cases he : g x = 0
  · rw [he,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  exact (hB x (subset_tsupport _ he)).trans (le_max_right _ _)

end WattSum.Probe
end

/-! ### MixBound -/

/-! One common derivative sequence for the three smooth cutoff functions. -/

noncomputable section
namespace WattSum.Probe
open Finset
open scoped ContDiff

variable {f : Space → ℂ} {ψ χ : ℝ → ℂ}

lemma regular_bound (h : ContDiff ℝ ∞ ψ) (hc : Supported ψ) (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ‖iteratedDeriv j ψ x‖ ≤ B := by
  have hu : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:=(1/2:ℝ)) (b:=(5/2:ℝ))) fun _ ht =>
      ⟨le_of_not_gt fun hh => ht (hc _ (.inl hh)),le_of_not_gt fun hh => ht (hc _ (.inr hh))⟩
  apply compact_bound _ (h.continuous_iteratedDeriv j (by simp))
  induction j with
  | zero => exact hu
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma deriv_all (h : ContDiff ℝ ∞ ψ) (j : ℕ) : Differentiable ℝ (iteratedDeriv j ψ) := by
  have hs : ContDiff ℝ ∞ (iteratedDeriv j ψ) := by
    induction j with
    | zero => rw [iteratedDeriv_zero]; exact h
    | succ j ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
  exact hs.differentiable (by simp)

lemma mixed_bound (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ B : ℕ → ℝ, (∀ j, 0 < B j) ∧
      ∀ h i j p, ‖stepX f h i j p‖ ≤ B (h+i+j) := by
  choose C hp hb using fun (h i j : ℕ) =>
    compact_bound (compactX hf hc h i j) (smoothX hf h i j).continuous
  let D := fun n => range (n+1)
  let T := fun n => ∑ h ∈ D n, ∑ i ∈ D n, ∑ j ∈ D n, C h i j
  have hv (h i n : ℕ) : 0 ≤ ∑ j ∈ D n, C h i j := sum_nonneg fun j _ => (hp ..).le
  have hu (h n : ℕ) : 0 ≤ ∑ i ∈ D n, ∑ j ∈ D n, C h i j := sum_nonneg fun i _ => hv _ _ _
  refine ⟨fun n => 1+T n,fun n => add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun h _ => hu h n),fun h i j p => ?_⟩
  refine (hb h i j p).trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
  refine le_trans ?_ (single_le_sum (f:=fun h => ∑ i' ∈ D _, ∑ j' ∈ D _, C h i' j')
    (fun h _ => hu _ _) (show h ∈ D (h+i+j) from mem_range.mpr (by omega)))
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ j' ∈ D _, C h i j')
    (fun i _ => hv _ _ _) (show i ∈ D (h+i+j) from mem_range.mpr (by omega)))
  exact single_le_sum (f:=C h i) (fun k _ => (hp ..).le)
    (show j ∈ D (h+i+j) from mem_range.mpr (by omega))

def pinned (f : Space → ℂ) : Test := fun _ _ x y z => f (x,y,z)

lemma mixed_of (hf : ContDiff ℝ ∞ f) {B : ℕ → ℝ}
    (hb : ∀ h i j p, ‖stepX f h i j p‖ ≤ B (h+i+j)) : Mixed B (pinned f) := by
  refine ⟨fun _ _ j x y => ?_,fun _ _ i j x z => ?_,fun _ _ h i j y z => ?_,
    fun _ _ h i j => ⟨(smoothX hf h i j).continuous,fun x y z => hb _ _ _ (x,y,z)⟩⟩
  · have hh : ContDiff ℝ ∞ (fun z : ℝ => (x,y,z)) := by fun_prop
    exact ((smoothZ hf j).comp hh).differentiable (by simp)
  · have hh : ContDiff ℝ ∞ (fun y : ℝ => (x,y,z)) := by fun_prop
    exact ((smoothY hf i j).comp hh).differentiable (by simp)
  · have hh : ContDiff ℝ ∞ (fun x : ℝ => (x,y,z)) := by fun_prop
    exact ((smoothX hf h i j).comp hh).differentiable (by simp)

theorem assemble (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ha : InBox (pinned f)) (hψ : ContDiff ℝ ∞ ψ) (sψ : Supported ψ)
    (hχ : ContDiff ℝ ∞ χ) (sχ : Supported χ) :
    ∃ B : ℕ → ℝ, (∀ j, 0 < B j) ∧ ∃ a : Data B,
      a.sign = 1 ∧ a.left = ψ ∧ a.right = χ ∧ a.test = pinned f := by
  obtain ⟨A,hA,hf'⟩ := mixed_bound hf hc
  choose U hU hψ' using regular_bound hψ sψ
  choose V hV hχ' using regular_bound hχ sχ
  let B := fun j => A j + U j + V j
  have hb (j : ℕ) : 0 < B j := add_pos (add_pos (hA j) (hU j)) (hV j)
  have hr : Regular B ψ := fun j => ⟨deriv_all hψ j,
    fun x => (hψ' j x).trans (by unfold B; linarith [hA j,hV j])⟩
  have hs : Regular B χ := fun j => ⟨deriv_all hχ j,
    fun x => (hχ' j x).trans (le_add_of_nonneg_left (add_pos (hA j) (hU j)).le)⟩
  have hm : Mixed B (pinned f) := mixed_of hf fun h i j p => (hf' _ _ _ p).trans
    ((le_add_of_nonneg_right (hU _).le).trans (le_add_of_nonneg_right (hV _).le))
  exact ⟨B,hb,⟨1,.inl rfl,ψ,χ,pinned f,sψ,sχ,hr,hs,ha,hm⟩,rfl,rfl,rfl,rfl⟩

end WattSum.Probe
end

/-! ### Balance -/

/-! A bilinear spectral bound with independent heights.

Adapted from DIBound00, RedTeamSplitSwitchUpper, based on
Erdos287.ClassicalDI.CorrectedBound, copyright the Erdos287 contributors,
Apache-2.0. Both heights are parameters here. -/

noncomputable section

namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform

open scoped ComplexConjugate

def loss (Y A B : ℝ) := (max 1 (Y^2 / (A*B))) ^ ((1:ℝ)/4)

lemma loss_one (Y A B : ℝ) : 1 ≤ loss Y A B :=
  Real.one_le_rpow (le_max_left _ _) (by norm_num)

lemma loss_balances {Y A B t : ℝ} (hy : 0 < Y) (ha : 0 < A) (hb : 0 < B)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    Y^(2*t) ≤ loss Y A B * A^t * B^t := by
  calc
    _ = (Y^2 / (A*B))^t * A^t * B^t := by
      rw [mul_assoc,← Real.mul_rpow ha.le hb.le,
        ←Real.mul_rpow (by positivity) (by positivity),div_mul_cancel₀ _ (by positivity),
        ← Real.rpow_natCast_mul hy.le]
      norm_num
    _ ≤ _ := by
      have h' : (Y^2 / (A*B))^t ≤ loss Y A B :=
        (Real.rpow_le_rpow (by positivity) (le_max_right _ _) ht).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) ht')
      gcongr

set_option maxHeartbeats 1200000 in
theorem two_weight_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →L[ℂ] H) 
    {Y A B C : ℝ} (hY : 0 < Y) (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C)
    (f : C(spectrum ℝ M, ℂ)) (r : spectrum ℝ M) (hr : (3 / 16 : ℝ) ≤ r.val)
    (hreg : 1 / 4 ≤ r.val → ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val)
    (hexc : r.val ∈ IntervalMean.exceptionalBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖f r‖ ≤ (C * loss Y A B) *
      growthRootWeight M A hA r *
        growthRootWeight M B hB r := by
  let hZ := hA
  by_cases hregular : 1 / 4 ≤ r.val
  · have hs : growthRootWeight M A hZ r = Real.sqrt (decayingRegularSurfaceWeight r.val) := by
      change A ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val) = _
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.rpow_zero, one_mul]
    have ht : growthRootWeight M B hB r = Real.sqrt (decayingRegularSurfaceWeight r.val) := by
      change B ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val) = _
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.rpow_zero, one_mul]
    change ‖f r‖ ≤ (C * loss Y A B) * growthRootWeight M A hZ r * growthRootWeight M B hB r
    rw [hs, ht, mul_assoc]
    rw [Real.mul_self_sqrt (decayingRegularSurfaceWeight_nonneg _)]
    exact (hreg hregular).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC (loss_one Y A B))
      (decayingRegularSurfaceWeight_nonneg _))
  · have hrE : r.val ∈ IntervalMean.exceptionalBand := ⟨hr, lt_of_not_ge hregular⟩
    have hpar := IntervalMean.exceptionalBand_parameter hrE
    have hh := (hexc hrE).trans (mul_le_mul_of_nonneg_left
      (loss_balances hY hA hB hpar.1 hpar.2) hC)
    have hd : decayingRegularSurfaceWeight r.val = 1 := by
      simp only [decayingRegularSurfaceWeight, regularSurfaceWeight,
        Real.sqrt_eq_zero_of_nonpos (show r.val - 1 / 4 ≤ 0 by linarith [hrE.2]),
        mul_zero, Real.cosh_zero, add_zero, one_pow, div_one]
    change ‖f r‖ ≤ (C * loss Y A B) * growthRootWeight M A hZ r * growthRootWeight M B hB r
    simp only [growthRootWeight, ContinuousMap.coe_mk, hd, Real.sqrt_one, mul_one]
    convert hh using 1
    ring

set_option maxHeartbeats 1200000 in
theorem two_sided {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (x y : Lp ℂ 2 (quotientArea N))
    (hmu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) x =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0))
    (hnu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) y =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0))
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ r : spectrum ℝ (bandLaplacian hN U), 1 / 4 ≤ r.val →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val)
    (hexc : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ IntervalMean.exceptionalBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖inner ℂ x (complexContinuousCalculus (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) f y)‖ ^ 2 ≤
      (C * loss Y A B) ^ 2 *
        (Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
          IntervalMean.surfaceMass hN A I (fun n => conj (a n)) hn0) *
        (Real.exp 301000 * (1 + Q / N) * (∑ n ∈ J, ‖b n‖ ^ 2) +
          IntervalMean.surfaceMass hN B J (fun n => conj (b n)) hm0) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  change scalarMeasure M hM x =
    scalarMeasure M hM (bandCoefficientVector hN U I a hn0) at hmu
  change scalarMeasure M hM y =
    scalarMeasure M hM (bandCoefficientVector hN U J b hm0) at hnu
  have hsupportI := IntervalMean.bandCoefficientVector_scalar_support hN U I a hn0
  have hsupportJ := IntervalMean.bandCoefficientVector_scalar_support hN U J b hm0
  let s := growthRootWeight M A hA
  let t := growthRootWeight M B hB
  let G := loss Y A B
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ᵐ r ∂scalarMeasure M hM y, r.val ∈ Icc (3 / 16 : ℝ) U := by
    rw [hnu]
    exact hsupportJ
  have hpt : ∀ᵐ r ∂scalarMeasure M hM y, ‖f r‖ ≤ (C * G) * s r * t r := by
    filter_upwards [hmem] with r hr
    exact two_weight_bound M hY hA hB hC f r hr.1
      (hreg r) (hexc r)
  have hcs := complexContinuousCalculus_weighted_cauchy M hM f s t (growthRootWeight_pos M A hA) x y hpt
  have ha : (∫ r, s r ^ 2 ∂scalarMeasure M hM x) ≤
      Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
        IntervalMean.surfaceMass hN A I (fun n => conj (a n)) hn0 := by
    rw [hmu]
    exact growthRootWeight_column_mass hN U hU A hA I a hP hn0 hnP hsupportI
  have hb : (∫ r, t r ^ 2 ∂scalarMeasure M hM y) ≤
      Real.exp 301000 * (1 + Q / N) * (∑ n ∈ J, ‖b n‖ ^ 2) +
      IntervalMean.surfaceMass hN B J (fun n => conj (b n)) hm0 := by
    rw [hnu]
    exact growthRootWeight_column_mass hN U hU B hB J b hQ hm0 hmQ hsupportJ
  have hmass : 0 ≤ Real.exp 301000 * (1 + P / N) * (∑ n ∈ I, ‖a n‖ ^ 2) +
      IntervalMean.surfaceMass hN A I (fun n => conj (a n)) hn0 := add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg hN hA.le I _ hn0)
  have hp := mul_le_mul ha hb (integral_nonneg (fun r => sq_nonneg (t r))) hmass
  apply hcs.trans
  convert mul_le_mul_of_nonneg_left hp (sq_nonneg (C * G)) using 1 <;> ring


end WattMean
end

/-! ### Band -/

/-! The estimate on a finite spectral band, valid at either cusp.
Based on DIBound00 of RedTeamSplitSwitchUpper, adapted from
Erdos287.ClassicalDI.CorrectedBound, copyright the Erdos287 contributors,
Apache-2.0. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform

open scoped ComplexConjugate

def cost {N : ℕ} (hN : 0 < N) (P A : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, n ≠ 0) : ℝ :=
  Real.exp 301000 * (1+P/N) * (∑ n ∈ I, ‖a n‖^2) +
    IntervalMean.surfaceMass hN A I a hn

lemma cost_nn {N : ℕ} (hN : 0 < N) {P A : ℝ} (hp : 0 ≤ P) (ha : 0 ≤ A)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, n ≠ 0) :
    0 ≤ cost hN P A I a hn := add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg hN ha I a hn)

lemma cost_ge {N : ℕ} (hN : 0 < N) {P A : ℝ} (hp : 0 ≤ P) (ha : 0 ≤ A)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, n ≠ 0) :
    (1+P/N) * (∑ n ∈ I, ‖a n‖^2) ≤ cost hN P A I a hn := by
  unfold cost
  rw [mul_assoc]
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (by positivity)
    (Real.one_le_exp (by norm_num))) (IntervalMean.surfaceMass_nonneg hN ha I a hn)

def arch {Y : ℝ} (g : LogTest Y) (A B : ℝ) :=
  2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * loss Y A B

lemma arch_nn {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (A B : ℝ) : 0 ≤ arch g A B :=
  mul_nonneg (mul_nonneg (by norm_num) (diRegularBudget_nonneg g hY))
    (zero_le_one.trans (loss_one Y A B))

set_option maxHeartbeats 1200000 in
theorem band {N : ℕ} (hN : 0 < N) (T : ℝ) (hT : 1/4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y A B : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool)
    (x : Lp ℂ 2 (quotientArea N))
    (hmu : scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) x =
      scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandCoefficientVector hN T I (fun n => conj (a n)) hn0)) :
    ‖inner ℂ x
      (complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandProfile hN T g hY same) (bandCoefficientVector hN T J b hm0))‖ ≤
      arch g A B * Real.sqrt (cost hN P A I a hn0) *
        Real.sqrt (cost hN Q B J (fun m => conj (b m)) hm0) := by
  let f := bandProfile hN T g hY same
  have hbase := diRegularBudget_nonneg g hY
  have hc : 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) :=
    mul_nonneg (by norm_num) hbase
  have hreg (r : spectrum ℝ (bandLaplacian hN T)) (hr : 1 / 4 ≤ r.val) :
      ‖f r‖ ≤
        (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)) *
          decayingRegularSurfaceWeight r.val := by
    cases same
    · exact (oppositeRegularProfile_upper hN T g hY r hr).trans
        (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hbase (by norm_num : (1 : ℝ) ≤ 2))
          (decayingRegularSurfaceWeight_nonneg _))
    · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
      rw [completeSameSignProfile_regular hN T g hY r hr]
      exact (sameSignRegularProfile_upper hN T g hY r).trans
        (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hbase (by norm_num : (1 : ℝ) ≤ 2))
          (decayingRegularSurfaceWeight_nonneg _))
  have hexc (r : spectrum ℝ (bandLaplacian hN T))
      (hr : r.val ∈ IntervalMean.exceptionalBand) :
      ‖f r‖ ≤
        (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)) *
          Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
    have hr' : r.val ∈ Selberg.exceptionalSpectralBand := ⟨hr.1, hr.2.le⟩
    cases same
    · exact CorrectedBound.oppositeRegularProfile_exceptional_upper hN T g hY r hr'
    · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
      rw [completeSameSignProfile_exceptional hN T g hY r hr.2.le]
      exact sameSignExceptionalProfile_upper hN T g hY r hr'
  have hh := two_sided hN T hT I J (fun n => conj (a n)) b
    hP hQ (zero_lt_one.trans_le hY) hA hB hn0 hm0 hnP hmQ
    x (bandCoefficientVector hN T J b hm0) hmu rfl f hc hreg hexc
  simp only [Complex.norm_conj, Complex.conj_conj] at hh
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (arch_nn g hY A B) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (cost_nn hN hP.le hA.le I a hn0),
    Real.sq_sqrt (cost_nn hN hQ.le hB.le J _ hm0)]
  simpa only [cost, arch, f, Complex.norm_conj] using hh

theorem band_mixed {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y A B : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) :
    ‖mixedBandPairing w hu hv T g hY I J a b hn0 hm0 same‖ ≤
      arch g A B * Real.sqrt (cost (Nat.mul_pos hu hv) P A I a hn0) *
        Real.sqrt (cost (Nat.mul_pos hu hv) Q B J (fun m => conj (b m)) hm0) := by
  let hN := Nat.mul_pos hu hv
  exact band hN T hT I J a b hP hQ hA hB g hY hn0 hm0 hnP hmQ same
    (CuspTransport.unitary w hu (bandCoefficientVector hN T I (fun n => conj (a n)) hn0))
    (band_scalarMeasure_unitary w hu hv T (bandLaplacian_isSelfAdjoint hN T) _
      (bandCoefficientVector_projection hN T I (fun n => conj (a n)) hn0))

end WattMean
end

/-! ### Positive -/

/-! Two-sided estimates on positive-frequency geometric sums. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight
open scoped ComplexConjugate Topology

variable {u v N : ℕ} {P Q A B Y : ℝ}

def barrier (g : LogTest Y) (A B : ℝ) :=
  400 * derivativeBudget g + 2 * arch g A B

lemma barrier_nn (g : LogTest Y) (hY : 1 ≤ Y) (A B : ℝ) : 0 ≤ barrier g A B := add_nonneg (mul_nonneg (by norm_num) (derivativeBudget_nonneg g))
    (mul_nonneg (by norm_num) (arch_nn g hY _ _))

def price (hN : 0 < N) (P A : ℝ)
    (I : Finset ℕ) (a : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) : ℝ :=
  cost hN P A (natCarrier I) (natCoefficient a) (natCarrier_nonzero I hi)

lemma price_ge (hN : 0 < N) (hP : 0 < P) (hA : 0 < A)
    (I : Finset ℕ) (a : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) :
    (1+P/N)*(∑ n ∈ I, ‖a n‖^2) ≤ price hN P A I a hi := by
  rw [←natCoefficient_energy]
  exact cost_ge hN hP.le hA.le _ _ _

lemma price_nn (hN : 0 < N) (hP : 0 < P) (hA : 0 < A)
    (I : Finset ℕ) (a : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) :
    0 ≤ price hN P A I a hi :=
  cost_nn hN hP.le hA.le _ _ _

theorem positive_limit (hN : 0 < N) (hP : 0 < P) (hQ : 0 < Q)
    (hA : 0 < A) (hB : 0 < B)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (g : LogTest Y) (hy : 1 ≤ Y) {z H : ℂ} {G : ℕ → ℂ}
    (ht : Tendsto (fun j => H - G j) atTop (𝓝 z))
    (hh : ‖H‖ ≤ 400 * derivativeBudget g *
      Real.sqrt ((1+P/N)*(∑ n ∈ I, ‖a n‖^2)) *
      Real.sqrt ((1+Q/N)*(∑ n ∈ J, ‖b n‖^2)))
    (hg : ∀ j : ℕ, 1/4 ≤ (j:ℝ) → ‖G j‖ ≤ arch g A B *
      Real.sqrt (price hN P A I a hi) *
      Real.sqrt (price hN Q B J (fun n => conj (b n)) hj)) :
    ‖z‖ ≤ barrier g A B * Real.sqrt (price hN P A I a hi) *
      Real.sqrt (price hN Q B J (fun n => conj (b n)) hj) := by
  refine le_of_tendsto ht.norm ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((1:ℝ)/4))] with j hj'
  have hl := price_ge hN hP hA I a hi
  have hr := price_ge hN hQ hB J (fun n => conj (b n)) hj
  simp only [Complex.norm_conj] at hr
  have hd := derivativeBudget_nonneg g
  have ha := arch_nn g hy A B
  refine (norm_sub_le _ _).trans ((add_le_add hh (hg j hj')).trans ?_)
  conv_rhs => rw [barrier,add_mul,add_mul]
  apply add_le_add
  · gcongr
  · gcongr
    linarith

set_option maxHeartbeats 1200000 in
theorem positive_mixed (hu : 1 < u) (hv : 0 < v) (hc : u.Coprime v)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖sameSignMixedGeometry (by omega : 0 < u) hv I J
        (fun n => conj (a n)) b hi hj g (zero_lt_one.trans_le hy)‖ ≤
      barrier g A B * Real.sqrt (price (Nat.mul_pos (by omega : 0 < u) hv) P A I a hi) *
      Real.sqrt (price (Nat.mul_pos (by omega : 0 < u) hv) Q B J (fun n => conj (b n)) hj) := by
  let hu' : 0 < u := by omega
  let hN := Nat.mul_pos hu' hv
  let _ : NeZero (u*v) := ⟨hN.ne'⟩
  let w := CuspNormalizer.cuspData u v hc
  have ht := band_sameSign_mixed_columns_trace w hu hv I J (fun n => conj (a n)) b hi hj g hy
  refine positive_limit hN hP hQ hA hB I J a b hi hj g hy ht ?_ ?_
  · simpa only [Complex.norm_conj] using
      mixedHolomorphicPairing_bound w hu' g I J (fun n => conj (a n)) b
        hP hQ hi hj hip hjq
  intro j hj'

  rw [natBandColumn_eq _ _ I _ hi,natBandColumn_eq _ _ J _ hj]
  exact band_mixed w hu' hv _ hj' (natCarrier I) (natCarrier J)
    (natCoefficient a) (natCoefficient b) hP hQ hA hB g hy
    (natCarrier_nonzero I hi) (natCarrier_nonzero J hj)
    (natCarrier_length I hip) (natCarrier_length J hjq) true

end WattMean
end

/-! ### Ordinary -/

/-! The cusp at infinity, including the diagonal case. Parts of the
band argument are adapted from RedTeamSplitSwitchUpper.DIBound01,
based on Erdos287, copyright the Erdos287 contributors, Apache-2.0. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight HolomorphicPoincare HolomorphicSieve
open Erdos287.SpectralGap.Hecke
open scoped ComplexConjugate Topology ModularForm

variable {N v : ℕ} {P Q A B Y : ℝ}

lemma translate_identity {k : ℕ} (f : Forms (1*v) k) :
    cuspTranslate (identityNormalizer v).inverse zero_lt_one f = f := by
  ext z
  have h := cuspTranslate_coe (identityNormalizer v).inverse zero_lt_one f
  rw [normalizerGL,CuspNormalizer.Data.element_inverse,identityNormalizer_element,
    inv_one,map_one] at h
  simpa using congrFun h z

lemma holo_eq [NeZero (1*v)] (g : LogTest Y) (n m : ℕ) :
    mixedNeumannHolomorphicSpectrum (identityNormalizer v) zero_lt_one g n m =
      neumannHolomorphicSpectrum g (1*v) n m := by
  unfold mixedNeumannHolomorphicSpectrum neumannHolomorphicSpectrum
  simp only [translate_identity]

def holo (N : ℕ) [NeZero N] (g : LogTest Y) (I J : Finset ℕ) (a b : ℕ → ℂ) :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) * neumannHolomorphicSpectrum g N n m

theorem holo_bound (N : ℕ) [NeZero N] (g : LogTest Y) (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hP : 0 < P) (hQ : 0 < Q)
    (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q) :
    ‖holo N g I J a b‖ ≤ 400 * derivativeBudget g *
      Real.sqrt ((1+P/N)*(∑ n ∈ I, ‖a n‖^2)) *
      Real.sqrt ((1+Q/N)*(∑ n ∈ J, ‖b n‖^2)) := by
  have h := mixedHolomorphicPairing_bound (identityNormalizer N) zero_lt_one g I J a b
    hP hQ hi hj hip hjq
  unfold mixedHolomorphicPairing at h
  simp_rw [holo_eq] at h
  simpa only [Nat.one_mul,holo] using h

def same_ordinary (N : ℕ) (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : LogTest Y) (hY : 0 < Y) : ℂ :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) *
    ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
      (by exact_mod_cast (hn n n.property).ne') (by exact_mod_cast (hm m m.property).ne')
      (div_pos (Real.exp_pos (-10)) hY) g.physical

set_option maxHeartbeats 1200000 in
theorem ordinary_profile (hN : 0 < N) (T : ℝ) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (g : LogTest Y) (hY : 1 ≤ Y) :
    sameSignOrdinaryMaassBandPairing hN T g n m hn hm =
      inner ℂ (bandRadialCoefficient hN T (m : ℤ) (by exact_mod_cast hm.ne'))
        (complexContinuousCalculus (bandLaplacian hN T)
          (bandLaplacian_isSelfAdjoint hN T)
          (CorrectedBound.completeSameSignProfile hN T g hY)
          (bandRadialCoefficient hN T (n : ℤ) (by exact_mod_cast hn.ne'))) := by
  let x := bandRadialCoefficient hN T (m : ℤ) (by exact_mod_cast hm.ne')
  let y := bandRadialCoefficient hN T (n : ℤ) (by exact_mod_cast hn.ne')
  let f := CorrectedBound.completeSameSignProfile hN T g hY
  refine Eq.trans ?_ (complexContinuousCalculus_pairing_spectrum (bandLaplacian hN T)
    (bandLaplacian_isSelfAdjoint hN T) f x y).symm
  refine spectrumMatrixSpectralIntegral_congr_ae_pair (bandLaplacian hN T)
    (bandLaplacian_isSelfAdjoint hN T) (fun t => sameSignPositiveMultiplier g t.val) f x y ?_ ?_
  · filter_upwards [bandRadialCoefficient_selberg_support hN T (m:ℤ)
      (by exact_mod_cast hm.ne')] with r hr
    exact (completeSameSignProfile_eq_bandProfile hN T g hY r hr).symm
  · filter_upwards [bandRadialCoefficient_selberg_support hN T (n:ℤ)
      (by exact_mod_cast hn.ne')] with r hr
    exact (completeSameSignProfile_eq_bandProfile hN T g hY r hr).symm

set_option maxHeartbeats 1200000 in
theorem ordinary_trace [NeZero N] (hN : 0 < N)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ => holo N g I J a b -
      inner ℂ (natBandColumn hN (j : ℝ) I a)
        (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
          (bandLaplacian_isSelfAdjoint hN (j : ℝ))
          (CorrectedBound.completeSameSignProfile hN (j : ℝ) g hY)
          (natBandColumn hN (j : ℝ) J b))) atTop
      (𝓝 (same_ordinary N I J a b hm hn g (zero_lt_one.trans_le hY))) := by
  let f (j : ℕ) (m : I) (n : J) : ℂ := (star (a m) * b n) *
    (neumannHolomorphicSpectrum g N n m -
      sameSignOrdinaryMaassBandPairing hN (j : ℝ) g n m (hn n n.property) (hm m m.property))
  have ht : Tendsto (fun j => ∑ m : I, ∑ n : J, f j m n) atTop
      (𝓝 (same_ordinary N I J a b hm hn g (zero_lt_one.trans_le hY))) := by
    apply tendsto_finsetSum
    intro m _
    apply tendsto_finsetSum
    intro n _
    exact (nAtive_sameSign_ordinary_trace hN (hn n n.property) (hm m m.property)
      g hY).const_mul _
  refine ht.congr (fun j => Eq.symm ?_)
  rw [natBandColumn_eq_radial_sum hN _ I a hm, natBandColumn_eq_radial_sum hN _ J b hn]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold holo
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  dsimp only [f]
  rw [ordinary_profile hN (j : ℝ) (hn n n.property) (hm m m.property) g hY]
  simp only [starRingEnd_apply]
  ring

end WattMean
end

/-! ### Negative -/

/-! The raw, opposite-sign Kloosterman sum in the same normalization. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight
open scoped ComplexConjugate Topology

variable {u v N : ℕ} {P Q A B Y : ℝ}

lemma negative_limit (hN : 0 < N)
    (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hi : ∀ n ∈ I, n ≠ 0) (hj : ∀ n ∈ J, n ≠ 0)
    (g : LogTest Y) (hy : 1 ≤ Y) {z : ℂ} {G : ℕ → ℂ}
    (ht : Tendsto G atTop (𝓝 ((2/Real.pi:ℝ) • z)))
    (hg : ∀ j : ℕ, 1/4 ≤ (j:ℝ) → ‖G j‖ ≤ arch g A B *
      Real.sqrt (cost hN P A I a hi) *
      Real.sqrt (cost hN Q B J (fun n => conj (b n)) hj)) :
    ‖z‖ ≤ barrier g A B * Real.sqrt (cost hN P A I a hi) *
      Real.sqrt (cost hN Q B J (fun n => conj (b n)) hj) := by
  have h := le_of_tendsto ht.norm (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((1:ℝ)/4)) |>.mono hg)
  have hpi := Real.pi_pos
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at h
  have hh : 1 ≤ 2*(2/Real.pi) := by
    rw [←mul_div_assoc,le_div_iff₀ hpi]
    linarith [Real.pi_le_four]
  have hd := derivativeBudget_nonneg g
  have ha := arch_nn g hy A B
  refine (le_mul_of_one_le_left (norm_nonneg _) hh).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [←mul_assoc,←mul_assoc]
  gcongr
  unfold barrier
  linarith

theorem negative_mixed (hu : 1 < u) (hv : 0 < v) (hc : u.Coprime v)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hi : ∀ n ∈ I, n < 0) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n.natAbs:ℝ) ≤ 2*P)
    (hjq : ∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖mixedOppositeRawGeometry (by omega : 0 < u) hv I J
        (fun n => conj (a n)) b hi hj g (zero_lt_one.trans_le hy)‖ ≤
      barrier g A B * Real.sqrt (cost (Nat.mul_pos (by omega : 0 < u) hv)
        P A I a (fun n h => (hi n h).ne)) *
      Real.sqrt (cost (Nat.mul_pos (by omega : 0 < u) hv)
        Q B J (fun n => conj (b n)) (fun n h => (hj n h).ne')) := by
  let hu' : 0 < u := by omega
  let hN := Nat.mul_pos hu' hv
  let w := CuspNormalizer.cuspData u v hc
  have ht := band_opposite_mixed_bilinear_trace w hu hv I J (fun n => conj (a n)) b
    hi hj g (zero_lt_one.trans_le hy)
  have hr := mixedOppositeRawGeometry_eq hu' hv I J (fun n => conj (a n)) b
    hi hj g (zero_lt_one.trans_le hy)
  have hh := congrArg (fun z : ℂ => (2/Real.pi:ℝ) • z) hr
  rw [smul_smul,show (2/Real.pi:ℝ)*(Real.pi/2) = 1 by
    field_simp [Real.pi_ne_zero],one_smul] at hh
  rw [←hh] at ht
  refine negative_limit hN I J a b (fun n h => (hi n h).ne)
    (fun n h => (hj n h).ne') g hy ht ?_
  exact fun j hj' => band_mixed w hu' hv _ hj' I J a b hP hQ hA hB g hy
    (fun n h => (hi n h).ne) (fun n h => (hj n h).ne') hip hjq false

end WattMean
end

/-! ### OrdinarySigns -/

/-! Bounds at infinity for both signs. The ordinary opposite-sign trace
uses the argument in BlueKloostermanModulationV2.Pack47 at arbitrary
level. The bilinear step adapts RedTeamSplitSwitchUpper.DIAux01,
based on Erdos287 (copyright the Erdos287 contributors, Apache-2.0). -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight
open scoped ComplexConjugate Topology

variable {N : ℕ} {P Q A B Y : ℝ}

theorem positive_ordinary (hN : 0 < N)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hi : ∀ n ∈ I, 0 < n) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n:ℝ) ≤ 2*P) (hjq : ∀ n ∈ J, (n:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖same_ordinary N I J (fun n => conj (a n)) b hi hj g (zero_lt_one.trans_le hy)‖ ≤
      barrier g A B * Real.sqrt (price hN P A I a hi) *
      Real.sqrt (price hN Q B J (fun n => conj (b n)) hj) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  have ht := ordinary_trace hN I J (fun n => conj (a n)) b hi hj g hy
  refine positive_limit hN hP hQ hA hB I J a b hi hj g hy ht ?_ ?_
  · simpa only [Complex.norm_conj] using
      holo_bound N g I J (fun n => conj (a n)) b hP hQ hi hj hip hjq
  intro j hj'
  rw [natBandColumn_eq _ _ I _ hi,natBandColumn_eq _ _ J _ hj]
  exact band hN _ hj' (natCarrier I) (natCarrier J)
    (natCoefficient a) (natCoefficient b) hP hQ hA hB g hy
    (natCarrier_nonzero I hi) (natCarrier_nonzero J hj)
    (natCarrier_length I hip) (natCarrier_length J hjq) true _ rfl

private lemma two_pi_smul_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : E) :
    (2 / Real.pi : ℝ) • Inner.inner ℂ u ((Real.pi / 2 : ℝ) • v) = Inner.inner ℂ u v := by
  have h : ((Real.pi / 2 : ℝ) • v) = ((Real.pi / 2 : ℝ) : ℂ) • v := (Complex.coe_smul _ _).symm
  rw [h, inner_smul_right, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp, Complex.ofReal_one, one_mul]

private theorem opposite_trace (hN : 0 < N) {n m : ℤ} (hn : 0 < n) (hm : m < 0) {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => Inner.inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m (ne_of_lt hm))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (oppositeRegularProfile hN (j : ℝ) g)
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 ((2 / Real.pi : ℝ) • ordinaryPhysicalGeometricSum N (ne_of_gt hn) (ne_of_lt hm)
        (div_pos (Real.exp_pos (-10)) hY) g.physical)) := by
  let l := Real.exp (-10) / Y
  let U := Real.exp 10 / Y
  have hl : 0 < l := div_pos (Real.exp_pos _) hY
  have hlU : l ≤ U := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) hY.le
  have hcut : ∀ P, g.physical P ≠ 0 → l ≤ P ∧ P ≤ U := by
    intro P hP
    exact ⟨(logTest_physical_support g hY hP).1, (logTest_physical_support g hY hP).2.1⟩
  have hlower : ∀ z ∈ tsupport g.profile, l ≤ Real.exp z := by
    intro z hz
    exact (div_le_iff₀ hY).mpr (by simpa only [mul_comm] using (g.window_on_tsupport hz).1)
  have hdi := ordinary_singleton_di_tendsto_of_cutoff_trace hN n m (ne_of_gt hn) (ne_of_lt hm)
    g hY hl hlower
    (ordinaryCutoffGeometricSum N (ne_of_gt hn) (ne_of_lt hm) hl g.physical)
    (ordinaryPhysicalGeometricSum N (ne_of_gt hn) (ne_of_lt hm) hl g.physical)
    (fun D hD => nAtiveDI_ordinary_cutoff_trace hN hn hm (logTest_physical_contDiff g hY)
      hl hlU (lt_of_lt_of_le zero_lt_one hD) hcut)
    (ordinaryCutoffGeometricSum_tendsto N (ne_of_gt hn) (ne_of_lt hm)
      (logTest_physical_continuous g hY) hl hcut)
  refine (hdi.const_smul (2 / Real.pi : ℝ)).congr fun j => ?_
  rw [complexCFC_diTestProfile_eq_opposite _ _ g hY, ContinuousLinearMap.smul_apply]
  exact two_pi_smul_inner _ _


def opposite_ordinary (N : ℕ) (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : LogTest Y) (hY : 0 < Y) : ℂ :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) *
    ordinaryPhysicalGeometricSum N (ne_of_gt (hn n n.property)) (ne_of_lt (hm m m.property))
      (div_pos (Real.exp_pos (-10)) hY) g.physical

set_option maxHeartbeats 1200000 in
theorem opposite_bilinear (hN : 0 < N)
    (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n) (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => inner ℂ
      (bandCoefficientVector hN (j : ℝ) I a (fun m hmI => ne_of_lt (hm m hmI)))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (oppositeRegularProfile hN (j : ℝ) g)
        (bandCoefficientVector hN (j : ℝ) J b (fun n hnJ => ne_of_gt (hn n hnJ))))) atTop
      (𝓝 ((2/Real.pi:ℝ) • opposite_ordinary N I J a b hm hn g hY)) := by
  let f : ℕ → I → J → ℂ := fun j m n => (star (a m) * b n) *
    inner ℂ (bandRadialCoefficient hN (j : ℝ) m (ne_of_lt (hm m m.property)))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (oppositeRegularProfile hN (j : ℝ) g)
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt (hn n n.property))))
  have ht : Tendsto (fun j => ∑ m : I, ∑ n : J, f j m n) atTop
      (𝓝 ((2/Real.pi:ℝ) • opposite_ordinary N I J a b hm hn g hY)) := by
    unfold opposite_ordinary
    simp_rw [Finset.smul_sum, ←mul_smul_comm]
    apply tendsto_finsetSum
    intro m hmI
    apply tendsto_finsetSum
    intro n hnJ
    exact (opposite_trace hN (hn n n.property) (hm m m.property) g hY).const_mul _
  have he (j : ℕ) : inner ℂ
      (bandCoefficientVector hN (j : ℝ) I a (fun m hmI => ne_of_lt (hm m hmI)))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (oppositeRegularProfile hN (j : ℝ) g)
        (bandCoefficientVector hN (j : ℝ) J b (fun n hnJ => ne_of_gt (hn n hnJ)))) =
      ∑ m : I, ∑ n : J, f j m n := by
    simp only [bandCoefficientVector, map_sum, map_smul, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, f]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hmI
    apply Finset.sum_congr rfl
    intro n hnJ
    simp only [starRingEnd_apply]
    ac_rfl
  simpa only [← he] using ht

theorem negative_ordinary (hN : 0 < N)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B)
    (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hi : ∀ n ∈ I, n < 0) (hj : ∀ n ∈ J, 0 < n)
    (hip : ∀ n ∈ I, (n.natAbs:ℝ) ≤ 2*P)
    (hjq : ∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*Q)
    (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖opposite_ordinary N I J (fun n => conj (a n)) b hi hj g (zero_lt_one.trans_le hy)‖ ≤
      barrier g A B * Real.sqrt (cost hN P A I a (fun n h => (hi n h).ne)) *
      Real.sqrt (cost hN Q B J (fun n => conj (b n)) (fun n h => (hj n h).ne')) := by
  have ht := opposite_bilinear hN I J (fun n => conj (a n)) b hi hj g (zero_lt_one.trans_le hy)
  refine negative_limit hN I J a b (fun n h => (hi n h).ne)
    (fun n h => (hj n h).ne') g hy ht ?_
  exact fun j hj' => band hN _ hj' I J a b hP hQ hA hB g hy
    (fun n h => (hi n h).ne) (fun n h => (hj n h).ne') hip hjq false _ rfl

end WattMean
end

/-! ### Geometry -/

/-! Exact log coordinates and finite geometric support on a dyadic pair. -/

noncomputable section
namespace WattSpec
open Finset Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate

def kernel (r s c : ℕ) (ε : ℤ) (m n : ℕ) := geomTerm r s c ε (fun _ => 1) m n
def scale (r s : ℕ) (C : ℝ) (M N : ℕ) := 4*Real.pi*Real.sqrt ((M:ℝ)*N) / (s*C*Real.sqrt r)
def shift (M m : ℕ) := Real.log (Real.sqrt ((m:ℝ)/M))
def coord (C : ℝ) (c : ℕ) := Real.log ((c:ℝ)/C)
def spanC (C : ℝ) := Icc 1 ⌊C*Real.exp 10⌋₊

variable {r s c M N m n : ℕ} {ε : ℤ} {C : ℝ} {S T : Finset ℕ}

lemma scale_pos (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (hm : 0 < M) (hn : 0 < N) :
    0 < scale r s C M N := by unfold scale; positivity

lemma exp_coord (hC : 0 < C) (hc : 0 < c) : Real.exp (coord C c) = (c:ℝ)/C :=
  Real.exp_log (by positivity)

lemma exp_shift (hM : 0 < M) (hm : 0 < m) : Real.exp (shift M m) = Real.sqrt ((m:ℝ)/M) :=
  Real.exp_log (by positivity)

lemma Slot.shift_le (h : Slot S M) (hm : m ∈ S) : |shift M m| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (h.sub hm)
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr h.one
  have hlo : 1 ≤ (m:ℝ)/M := (one_le_div hM).mpr (by exact_mod_cast h₁)
  have hhi : (m:ℝ)/M ≤ 2 := (div_le_iff₀ hM).mpr (by exact_mod_cast h₂.le)
  have hlo' : 1 ≤ Real.sqrt ((m:ℝ)/M) := by simpa using Real.sqrt_le_sqrt hlo
  have hhi' : Real.sqrt ((m:ℝ)/M) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  unfold shift
  rw [abs_of_nonneg (Real.log_nonneg hlo')]
  linarith [Real.log_le_sub_one_of_pos (one_pos.trans_le hlo')]

lemma coord_eq (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (hc : 0 < c)
    (hM : 0 < M) (hN : 0 < N) (hm : 0 < m) (hn : 0 < n) :
    Real.log ((4*Real.pi*Real.sqrt ((m:ℝ)*n) / ((↑(s*c:ℕ):ℝ)*Real.sqrt r)) /
      scale r s C M N) = shift M m + shift N n - coord C c := by
  have hx := scale_pos hr hs hC hM hN
  apply Real.exp_injective
  rw [Real.exp_log (by positivity),Real.exp_sub,Real.exp_add,exp_shift hM hm,exp_shift hN hn,
    exp_coord hC hc,scale,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg m),
    Real.sqrt_mul (Nat.cast_nonneg M),Real.sqrt_div (Nat.cast_nonneg m),
    Real.sqrt_div (Nat.cast_nonneg n)]
  field_simp

lemma term_eq (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (hc : 0 < c)
    (hM : 0 < M) (hN : 0 < N) (hm : 0 < m) (hn : 0 < n) (φ : ℝ → ℂ) :
    geomTerm r s c ε (fun w => φ (Real.log (w / scale r s C M N))) m n =
      kernel r s c ε m n * φ (shift M m + shift N n - coord C c) := by
  unfold kernel geomTerm
  split
  · dsimp only
    rw [coord_eq hr hs hC hc hM hN hm hn]
    ring
  · rw [zero_mul]

lemma in_span (hC : 0 < C) (hc : 0 < c) (hk : coord C c ≤ 10) : c ∈ spanC C := by
  refine mem_Icc.mpr ⟨hc,Nat.le_floor ?_⟩
  have h' := Real.exp_le_exp.mpr hk
  rw [exp_coord hC hc] at h'
  exact (div_le_iff₀ hC).mp h' |>.trans_eq (mul_comm _ _)

lemma geom_sum (hr : 0 < r) (hs : 0 < s) (hC : 0 < C)
    (hS : Slot S M) (hT : Slot T N) (hm : m ∈ S) (hn : n ∈ T) (ξ : ℝ) :
    geom r s ε (fun w => linear ξ (Real.log (w / scale r s C M N))) m n =
      ∑ c ∈ spanC C, kernel r s c ε m n * linear ξ (shift M m + shift N n - coord C c) := by
  unfold geom
  rw [tsum_eq_sum (s:=spanC C)]
  · exact sum_congr rfl fun c hc => term_eq hr hs hC (mem_Icc.mp hc).1
      hS.one hT.one (hS.pos _ hm) (hT.pos _ hn) _
  intro c hc
  rcases Nat.eq_zero_or_pos c with h|h
  · simp [geomTerm,h]
  rw [term_eq hr hs hC h hS.one hT.one (hS.pos _ hm) (hT.pos _ hn),linear]
  have hv : shift M m + shift N n - coord C c ∉ Set.Icc (-8:ℝ) 8 :=
    fun hh => hc (in_span hC h (by
      linarith [hh.1,(abs_le.mp (hS.shift_le hm)).2,(abs_le.mp (hT.shift_le hn)).2]))
  rw [cut_zero hv,zero_mul,mul_zero]

end WattSpec
end

/-! ### Separate -/

/-! Two applications of Mellin inversion for independent row and column factors. -/

noncomputable section
namespace WattSpec
open Finset
open scoped FourierTransform

theorem separate {ι : Type*} {J K L : ℝ} (s : Finset ι) (a : ι → ℂ) (x : ι → ℝ)
    (F G : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Envelope (F i) K) (hg : ∀ i ∈ s, Envelope (G i) L)
    (h : ∀ ξ η, ‖∑ i ∈ s, a i * (𝓕 (F i) ξ * 𝓕 (G i) η) * wave ((ξ-η)*x i)‖ ≤
      J * cap ξ * major K ξ * (cap η * major L η)) :
    ‖∑ i ∈ s, a i * G i (-x i) * F i (x i)‖ ≤ J * tax L * tax K := by
  refine absorb (J := J * tax L) s (fun i => a i * G i (-x i)) x F hf ?_
  intro ξ
  have h' : ∀ η, ‖∑ i ∈ s, (a i * (wave (ξ*x i) * 𝓕 (F i) ξ)) *
      (wave (η*(-x i)) * 𝓕 (G i) η)‖ ≤ J * cap ξ * major K ξ * cap η * major L η := by
    intro η
    refine le_trans ?_ ((h ξ η).trans_eq (by ring))
    apply le_of_eq
    apply congrArg (fun z : ℂ => ‖z‖)
    refine sum_congr rfl fun i hi => ?_
    rw [show (ξ-η)*x i = ξ*x i+η*(-x i) by ring,wave_add]
    ring
  refine le_trans ?_ ((absorb (J := J * cap ξ * major K ξ) s (fun i => a i * (wave (ξ*x i) * 𝓕 (F i) ξ))
    (fun i => -x i) G hg h').trans_eq (by ring))
  apply le_of_eq
  apply congrArg (fun z : ℂ => ‖z‖)
  refine sum_congr rfl fun i hi => ?_
  ring

end WattSpec
end

/-! ### Coordinates -/

/-! A bilinear estimate in log coordinates with a row weight and a column weight. -/

noncomputable section
namespace WattSpec
open Finset
open scoped ComplexConjugate FourierTransform

variable {δ θ R C K L U V H : ℝ} {r s M N : ℕ} {S T : Finset ℕ} {ε : ℤ}

lemma separate_three {J : ℝ} (S T W : Finset ℕ) (a : ℕ → ℕ → ℕ → ℂ) (x : ℕ → ℝ)
    (F G : ℕ → ℝ → ℂ) (hf : ∀ n ∈ T, Envelope (F n) K) (hg : ∀ m ∈ S, Envelope (G m) L)
    (h : ∀ ξ η, ‖∑ m ∈ S, ∑ n ∈ T, ∑ c ∈ W, a m n c *
       (𝓕 (F n) ξ * 𝓕 (G m) η) * wave ((ξ-η)*x c)‖ ≤
      J * cap ξ * major K ξ * (cap η * major L η)) :
    ‖∑ m ∈ S, ∑ n ∈ T, ∑ c ∈ W, a m n c * G m (-x c) * F n (x c)‖ ≤ J * tax L * tax K := by
  have h' := separate (J:=J) (K:=K) (L:=L) (S ×ˢ T ×ˢ W)
    (fun p => a p.1 p.2.1 p.2.2) (fun p => x p.2.2) (fun p => F p.2.1) (fun p => G p.1)
    (fun p hp => hf _ (mem_product.mp (mem_product.mp hp).2).1)
    (fun p hp => hg _ (mem_product.mp hp).1) (by simpa only [sum_product] using h)
  simpa only [sum_product] using h'

def curved (r s M N : ℕ) (C : ℝ) (ε : ℤ) (d : ℕ → ℂ) (m n c : ℕ) :=
  d n * kernel r s c ε m n * cut (shift M m + shift N n - coord C c)

def ltCoeff (M : ℕ) (G : ℕ → ℝ → ℂ) (ξ η : ℝ) (m : ℕ) :=
  conj (𝓕 (G m) η * wave ((ξ-η)*shift M m))
def rtCoeff (N : ℕ) (F : ℕ → ℝ → ℂ) (d : ℕ → ℂ) (ξ η : ℝ) (n : ℕ) :=
  d n * 𝓕 (F n) ξ * wave ((ξ-η)*shift N n)

lemma mix_wave (α β x ξ : ℝ) :
    wave (ξ*x) = wave (ξ*α) * wave (ξ*β) * wave (-ξ*(α+β-x)) := by
  rw [←wave_add,←wave_add]
  exact congrArg wave (by ring)

lemma trace_coords (hr : 0 < r) (hs : 0 < s) (hC : 0 < C)
    (hS : Slot S M) (hT : Slot T N) (F G : ℕ → ℝ → ℂ) (d : ℕ → ℂ) (ξ η : ℝ) :
    ∑ m ∈ S, ∑ n ∈ T, ∑ c ∈ spanC C, curved r s M N C ε d m n c *
       (𝓕 (F n) ξ * 𝓕 (G m) η) * wave ((ξ-η)*coord C c) =
      trace r s ε (scale r s C M N) (linear (-(ξ-η))) S T
        (ltCoeff M G ξ η) (rtCoeff N F d ξ η) := by
  unfold trace
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  rw [geom_sum hr hs hC hS hT hm hn,mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [mix_wave (shift M m) (shift N n),ltCoeff,rtCoeff,curved,linear,starRingEnd_self_apply]
  ring

def logSum (r s : ℕ) (C : ℝ) (ε : ℤ) (S T : Finset ℕ)
    (d : ℕ → ℂ) (F G : ℕ → ℝ → ℂ) :=
  ∑ m ∈ S, ∑ n ∈ T, ∑ c ∈ spanC C,
    d n * kernel r s c ε m n * G m (-coord C c) * F n (coord C c)

lemma logSum_eq (hS : Slot S M) (hT : Slot T N)
    (F G : ℕ → ℝ → ℂ) (d : ℕ → ℂ) (hf : ∀ n ∈ T, ∀ u, F n u ≠ 0 → |u| ≤ 2) :
    logSum r s C ε S T d F G =
      ∑ m ∈ S, ∑ n ∈ T, ∑ c ∈ spanC C,
        curved r s M N C ε d m n c * G m (-coord C c) * F n (coord C c) := by
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => sum_congr rfl fun c _ => ?_
  by_cases h : F n (coord C c) = 0
  · rw [h,mul_zero,mul_zero]
  have hv : |shift M m + shift N n - coord C c| ≤ 4 :=
    (abs_sub ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans
      (by linarith [hS.shift_le hm,hT.shift_le hn,hf n hn _ h]))
  rw [curved,cut_one hv,mul_one]

theorem log_bound (hR : 0 < R) (h : TraceBound δ θ R)
    (hH : 0 < H) (ht : ∀ ξ, Test (linear ξ) (H*cap ξ))
    (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) (he : |ε| = 1) (hC : 0 < C)
    (hS : Slot S M) (hT : Slot T N) (F G : ℕ → ℝ → ℂ) (d : ℕ → ℂ)
    (hf : ∀ n ∈ T, ∀ u, F n u ≠ 0 → |u| ≤ 2)
    (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hF : ∀ n ∈ T, Envelope (F n) K) (hG : ∀ m ∈ S, Envelope (G m) L)
    (hv : 0 ≤ V) (hd : ∀ n ∈ T, ‖d n‖ ≤ V) :
    ‖logSum r s C ε S T d F G‖ ≤
      H * R * V * profile δ θ (scale r s C M N) (r*s) M N * tax L * tax K := by
  rw [logSum_eq hS hT F G d hf]
  refine separate_three _ _ _ _ _ F G hF hG ?_
  intro ξ η
  rw [trace_coords hr hs hC hS hT]
  have hu' := major_nn hl η
  have hv' := mul_nonneg hv (major_nn hk ξ)
  have h₁ (m : ℕ) (hm : m ∈ S) : ‖ltCoeff M G ξ η m‖ ≤ major L η := by
    rw [ltCoeff,Complex.norm_conj,norm_mul,norm_wave,mul_one]
    exact (hG m hm).hat η
  have h₂ (n : ℕ) (hn : n ∈ T) : ‖rtCoeff N F d ξ η n‖ ≤ V * major K ξ := by
    rw [rtCoeff,norm_mul,norm_wave,mul_one,norm_mul]
    exact mul_le_mul (hd n hn) ((hF n hn).hat ξ) (norm_nonneg _) hv
  have hx := scale_pos hr hs hC hS.one hT.one
  have hp := profile_nn δ θ (scale r s C M N) (r*s) M N
  refine (h hr hs hrs he hx hS hT hu' hv' h₁ h₂ (ht _)).trans ?_
  rw [show cap (-(ξ-η)) = cap (ξ-η) by simp only [cap,abs_neg]]
  have hm := major_nn hk ξ
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cap_sub ξ η) hH.le)
    (show 0 ≤ R * major L η * (V * major K ξ) *
      profile δ θ (scale r s C M N) (r*s) M N by positivity)).trans_eq ?_
  ring

end WattSpec
end
