import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate

/-! ### Section 4: Bivariate Kernel Bounds (eq. 14) -/

def bivSignedOffDiag (d M : ℕ) (pts : Fin M → Ed d) (ρ : ℝ) (S : Set (Ed d))
    (g : Ed d → Ed d → ℝ) : ℝ :=
  letI := Classical.decPred (fun p : Fin M => pts p ∈ S)
  (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S),
    ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ S), if p = q then 0 else g (pts p) (pts q))
  - ρ * (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S), ∫ y in S, g (pts p) y)
  - ρ * (∑ q ∈ Finset.univ.filter (fun q => pts q ∈ S), ∫ x in S, g x (pts q))
  + ρ ^ 2 * ∫ x in S, ∫ y in S, g x y

private lemma bivSignedOffDiag_add_diag {d M : ℕ} {pts : Fin M → Ed d} {ρ : ℝ} {S : Set (Ed d)}
    {g : Ed d → Ed d → ℝ}
    (h1 : ∀ q : Fin M, pts q ∈ S → IntegrableOn (fun x => g x (pts q)) S volume)
    (h2 : IntegrableOn (fun x => ∫ y in S, g x y) S volume) :
    letI := Classical.decPred (fun p : Fin M => pts p ∈ S)
    bivSignedOffDiag d M pts ρ S g +
      ∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S), g (pts p) (pts p) =
      eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (g x)) := by
  let _ := Classical.decPred (fun p : Fin M => pts p ∈ S)
  let F := Finset.univ.filter (fun p : Fin M => pts p ∈ S)
  unfold bivSignedOffDiag eucSigned
  change (∑ p ∈ F, ∑ q ∈ F, if p = q then 0 else g (pts p) (pts q)) -
      ρ * (∑ p ∈ F, ∫ y in S, g (pts p) y) -
      ρ * (∑ q ∈ F, ∫ x in S, g x (pts q)) +
      ρ ^ 2 * (∫ x in S, ∫ y in S, g x y) +
      ∑ p ∈ F, g (pts p) (pts p) =
    (∑ p ∈ F, ((∑ q ∈ F, g (pts p) (pts q)) - ρ * ∫ y in S, g (pts p) y)) -
      ρ * ∫ x in S, ((∑ q ∈ F, g x (pts q)) - ρ * ∫ y in S, g x y)
  have hdiag : (∑ p ∈ F, ∑ q ∈ F, if p = q then 0 else g (pts p) (pts q)) +
      ∑ p ∈ F, g (pts p) (pts p) = ∑ p ∈ F, ∑ q ∈ F, g (pts p) (pts q) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsplit : ∀ q ∈ F, g (pts p) (pts q) =
        (if p = q then 0 else g (pts p) (pts q)) + (if p = q then g (pts p) (pts q) else 0) := by
      intro q _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    simp [hp]
  have hint_sum : IntegrableOn (fun x => ∑ q ∈ F, g x (pts q)) S volume :=
    integrable_finsetSum F fun q hq => h1 q (Finset.mem_filter.mp hq).2
  have hint_outer : ∫ x in S, ((∑ q ∈ F, g x (pts q)) - ρ * ∫ y in S, g x y) =
      (∑ q ∈ F, ∫ x in S, g x (pts q)) - ρ * ∫ x in S, ∫ y in S, g x y := by
    rw [integral_sub hint_sum (h2.const_mul ρ),
      integral_finsetSum F (fun q hq => h1 q (Finset.mem_filter.mp hq).2),
      integral_const_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hint_outer]
  linarith [hdiag]

private def dX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E → ℝ) (u : E) (x y : E) : ℝ :=
  fderiv ℝ (fun x' => f x' y) x u

private def dY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E → ℝ) (w : E) (x y : E) : ℝ :=
  fderiv ℝ (fun y' => f x y') y w

private lemma dX_eq_and_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → E → ℝ} (hf : ContDiff ℝ (m + 1 : ℕ) (Function.uncurry f)) (u : E) :
    (∀ x y, dX f u x y = fderiv ℝ (Function.uncurry f) (x, y) (u, 0)) ∧
      ContDiff ℝ m (Function.uncurry (dX f u)) := by
  have heq : ∀ x y, dX f u x y = fderiv ℝ (Function.uncurry f) (x, y) (u, 0) := by
    intro x y
    have h1 : HasFDerivAt (fun x' : E => (x', y)) (ContinuousLinearMap.inl ℝ E E) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    have h2 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x, y)) (x, y) :=
      (hf.differentiable (by norm_cast) (x, y)).hasFDerivAt
    have hcomp := h2.comp x h1
    simpa [dX, Function.comp_def, Function.uncurry] using congrArg (fun L => L u) hcomp.fderiv
  refine ⟨heq, ?_⟩
  have hfun : Function.uncurry (dX f u) =
      (ContinuousLinearMap.apply ℝ ℝ (u, (0 : E))) ∘ fderiv ℝ (Function.uncurry f) := by
    funext ⟨x, y⟩; exact heq x y
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ (u, (0 : E))).contDiff.comp
    (hf.fderiv_right (by norm_cast))

private lemma dY_eq_and_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → E → ℝ} (hf : ContDiff ℝ (m + 1 : ℕ) (Function.uncurry f)) (w : E) :
    (∀ x y, dY f w x y = fderiv ℝ (Function.uncurry f) (x, y) (0, w)) ∧
      ContDiff ℝ m (Function.uncurry (dY f w)) := by
  have heq : ∀ x y, dY f w x y = fderiv ℝ (Function.uncurry f) (x, y) (0, w) := by
    intro x y
    have h1 : HasFDerivAt (fun y' : E => (x, y')) (ContinuousLinearMap.inr ℝ E E) y :=
      (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    have h2 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x, y)) (x, y) :=
      (hf.differentiable (by norm_cast) (x, y)).hasFDerivAt
    have hcomp := h2.comp y h1
    simpa [dY, Function.comp_def, Function.uncurry] using congrArg (fun L => L w) hcomp.fderiv
  refine ⟨heq, ?_⟩
  have hfun : Function.uncurry (dY f w) =
      (ContinuousLinearMap.apply ℝ ℝ ((0 : E), w)) ∘ fderiv ℝ (Function.uncurry f) := by
    funext ⟨x, y⟩; exact heq x y
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : E), w)).contDiff.comp
    (hf.fderiv_right (by norm_cast))

private lemma dY_dX_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) (u w x y : E) :
    dY (dX f u) w x y = dX (dY f w) u x y := by
  have hdx := (dX_eq_and_contDiff (m := 1) hf u).1
  have hdy := (dY_eq_and_contDiff (m := 1) hf w).1
  have hfd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (x, y) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero (x, y)
  have hlhs : dY (dX f u) w x y = fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (0, w) (u, 0) := by
    have hfun : (fun y' => dX f u x y') =
        (ContinuousLinearMap.apply ℝ ℝ (u, (0 : E))) ∘ (fderiv ℝ (Function.uncurry f)) ∘ (fun y' => (x, y')) := by
      funext y'; exact hdx x y'
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (u, (0 : E))).hasFDerivAt.comp y
      (hfd.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)))
    simpa [dY, hfun, Function.comp_def] using congrArg (fun L => L w) hcomp.fderiv
  have hrhs : dX (dY f w) u x y = fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (u, 0) (0, w) := by
    have hfun : (fun x' => dY f w x' y) =
        (ContinuousLinearMap.apply ℝ ℝ ((0 : E), w)) ∘ (fderiv ℝ (Function.uncurry f)) ∘ (fun x' => (x', y)) := by
      funext x'; exact hdy x' y
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ ((0 : E), w)).hasFDerivAt.comp x
      (hfd.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)))
    simpa [dX, hfun, Function.comp_def] using congrArg (fun L => L u) hcomp.fderiv
  rw [hlhs, hrhs]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (0, w) (u, 0)

private lemma iteratedFDeriv_two_eval_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (x : E) (v : Fin 2 → E) :
    iteratedFDeriv ℝ 2 F x v = fderiv ℝ (fun z => fderiv ℝ F z (v 1)) x (v 0) := by
  rw [iteratedFDeriv_two_apply]
  have h1 := (ContinuousLinearMap.apply ℝ ℝ (v 1)).hasFDerivAt.comp x
    ((hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero x).hasFDerivAt
  simpa [Function.comp_def] using (congrArg (fun L => L (v 0)) h1.fderiv).symm

private lemma iteratedFDeriv_x_eq_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {g : E → E → ℝ} (hg : ContDiff ℝ m (Function.uncurry g))
    {i : ℕ} (hi : i ≤ m) (x y : E) :
    iteratedFDeriv ℝ i (fun x' => g x' y) x =
      (iteratedFDeriv ℝ i (Function.uncurry g) (x, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E E) := by
  have hfun : (fun x' => g x' y) = (fun z : E × E => Function.uncurry g (z + (0, y))) ∘
      ContinuousLinearMap.inl ℝ E E := by funext x'; simp [Function.uncurry]
  have hshift : ContDiff ℝ m (fun z : E × E => Function.uncurry g (z + (0, y))) :=
    hg.comp (contDiff_id.add contDiff_const)
  rw [hfun, (ContinuousLinearMap.inl ℝ E E).iteratedFDeriv_comp_right hshift x (by exact_mod_cast hi),
    iteratedFDeriv_comp_add_right]
  simp

private lemma iteratedFDeriv_y_eq_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {g : E → E → ℝ} (hg : ContDiff ℝ m (Function.uncurry g))
    {j : ℕ} (hj : j ≤ m) (x y : E) :
    iteratedFDeriv ℝ j (g x) y =
      (iteratedFDeriv ℝ j (Function.uncurry g) (x, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ E E) := by
  have hfun : g x = (fun z : E × E => Function.uncurry g (z + (x, 0))) ∘
      ContinuousLinearMap.inr ℝ E E := by funext y'; simp [Function.uncurry]
  have hshift : ContDiff ℝ m (fun z : E × E => Function.uncurry g (z + (x, 0))) :=
    hg.comp (contDiff_id.add contDiff_const)
  rw [hfun, (ContinuousLinearMap.inr ℝ E E).iteratedFDeriv_comp_right hshift y (by exact_mod_cast hj),
    iteratedFDeriv_comp_add_right]
  simp

private lemma contDiff_iteratedFDeriv_x_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E → ℝ} (hg : ContDiff ℝ 4 (Function.uncurry g)) {i : ℕ} (hi : i ≤ 2)
    (x : E) (v : Fin i → E) :
    ContDiff ℝ 2 (fun y => iteratedFDeriv ℝ i (fun x' => g x' y) x v) := by
  have hfun : (fun y => iteratedFDeriv ℝ i (fun x' => g x' y) x v) =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E × E) ℝ (fun a => (v a, (0 : E)))) ∘
        (iteratedFDeriv ℝ i (Function.uncurry g)) ∘ (fun y => (x, y)) := by
    funext y
    rw [iteratedFDeriv_x_eq_uncurry (m := 4) hg (by omega)]
    rfl
  rw [hfun]
  have hcd_i : ContDiff ℝ 2 (iteratedFDeriv ℝ i (Function.uncurry g)) :=
    hg.iteratedFDeriv_right (by
      change (((2 + i : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞))
      exact_mod_cast (by omega : 2 + i ≤ 4))
  exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).contDiff.comp
    (hcd_i.comp (contDiff_const.prodMk contDiff_id))

private lemma mixed_deriv_comm_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E → ℝ} (hg : ContDiff ℝ 4 (Function.uncurry g))
    {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (x y : E) (v : Fin i → E) (w : Fin j → E) :
    iteratedFDeriv ℝ j (fun y' => iteratedFDeriv ℝ i (fun x' => g x' y') x v) y w =
      iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x v w := by
  have hcd_yj : ContDiff ℝ 2 (fun x' => iteratedFDeriv ℝ j (g x') y) := by
    have hfun : (fun x' => iteratedFDeriv ℝ j (g x') y) =
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin j => ContinuousLinearMap.inr ℝ E E)) ∘
          (iteratedFDeriv ℝ j (Function.uncurry g)) ∘ (fun x' => (x', y)) := by
      funext x'; exact iteratedFDeriv_y_eq_uncurry (m := 4) hg (by omega) x' y
    rw [hfun]
    have hcd_j : ContDiff ℝ 2 (iteratedFDeriv ℝ j (Function.uncurry g)) :=
      hg.iteratedFDeriv_right (by
        change (((2 + j : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞))
        exact_mod_cast (by omega : 2 + j ≤ 4))
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j => ContinuousLinearMap.inr ℝ E E)).contDiff.comp
      (hcd_j.comp (contDiff_id.prodMk contDiff_const))
  have hrhs_ev : iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x v w =
      iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y w) x v := by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ w
    have hcomp := L.iteratedFDeriv_comp_left (hcd_yj.contDiffAt (x := x)) (i := i)
      (by change ((i : ℕ) : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞); exact_mod_cast hi)
    exact (congrArg (fun M => M v) hcomp).symm
  rw [hrhs_ev]
  have hgx_s : ∀ y', ContDiff ℝ 2 (fun x' => g x' y') := fun y' =>
    (hg.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hgy_s : ∀ x', ContDiff ℝ 2 (g x') := fun x' =>
    (hg.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have h_i_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have h_j_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h_i_cases with rfl | rfl | rfl <;> rcases h_j_cases with rfl | rfl | rfl
  · simp [iteratedFDeriv_zero_apply]
  · simp [iteratedFDeriv_zero_apply]
  · simp [iteratedFDeriv_zero_apply]
  · simp [iteratedFDeriv_zero_apply]
  · simp only [iteratedFDeriv_one_apply]
    exact dY_dX_comm (hg.of_le (by norm_num)) (v 0) (w 0) x y
  · rw [iteratedFDeriv_two_eval_eq (contDiff_iteratedFDeriv_x_eval hg (by omega) x v)]
    simp only [iteratedFDeriv_one_apply]
    have h1 : ∀ y', fderiv ℝ (fun y'' => fderiv ℝ (fun x' => g x' y'') x (v 0)) y' (w 1) =
        dX (dY g (w 1)) (v 0) x y' := fun y' =>
      dY_dX_comm (hg.of_le (by norm_num)) (v 0) (w 1) x y'
    have h2 : ∀ x', iteratedFDeriv ℝ 2 (g x') y w = dY (dY g (w 1)) (w 0) x' y := fun x' =>
      iteratedFDeriv_two_eval_eq (hgy_s x') y w
    simp_rw [h1, h2]
    exact dY_dX_comm (dY_eq_and_contDiff (m := 3) hg (w 1) |>.2.of_le (by norm_num)) (v 0) (w 0) x y
  · simp [iteratedFDeriv_zero_apply]
  · simp only [iteratedFDeriv_one_apply]
    have hcd_y : ContDiff ℝ 2 (fun x' => dY g (w 0) x' y) :=
      ((dY_eq_and_contDiff (m := 3) hg (w 0)).2.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
    change fderiv ℝ (fun y' => iteratedFDeriv ℝ 2 (fun x' => g x' y') x v) y (w 0) =
      iteratedFDeriv ℝ 2 (fun x' => dY g (w 0) x' y) x v
    rw [iteratedFDeriv_two_eval_eq hcd_y]
    have h1 : ∀ y', iteratedFDeriv ℝ 2 (fun x' => g x' y') x v = dX (dX g (v 1)) (v 0) x y' := fun y' =>
      iteratedFDeriv_two_eval_eq (hgx_s y') x v
    simp_rw [h1]
    have hdx1_s : ContDiff ℝ 2 (Function.uncurry (dX g (v 1))) :=
      (dX_eq_and_contDiff (m := 3) hg (v 1)).2.of_le (by norm_num)
    change dY (dX (dX g (v 1)) (v 0)) (w 0) x y = _
    rw [dY_dX_comm hdx1_s (v 0) (w 0) x y]
    change dX (fun x' y' => dY (dX g (v 1)) (w 0) x' y') (v 0) x y = _
    have hcongr : (fun x' y' => dY (dX g (v 1)) (w 0) x' y') = dX (dY g (w 0)) (v 1) := by
      funext x' y'; exact dY_dX_comm (hg.of_le (by norm_num)) (v 1) (w 0) x' y'
    rw [hcongr]; rfl
  · have hcd_y2 : ContDiff ℝ 2 (fun x' => iteratedFDeriv ℝ 2 (g x') y w) :=
      (ContinuousMultilinearMap.apply ℝ _ ℝ w).contDiff.comp hcd_yj
    rw [iteratedFDeriv_two_eval_eq (contDiff_iteratedFDeriv_x_eval hg (by omega) x v),
      iteratedFDeriv_two_eval_eq hcd_y2]
    have hgx2 : ∀ y', iteratedFDeriv ℝ 2 (fun x' => g x' y') x v = dX (dX g (v 1)) (v 0) x y' := fun y' =>
      iteratedFDeriv_two_eval_eq (hgx_s y') x v
    have hgy2 : ∀ x', iteratedFDeriv ℝ 2 (g x') y w = dY (dY g (w 1)) (w 0) x' y := fun x' =>
      iteratedFDeriv_two_eval_eq (hgy_s x') y w
    simp_rw [hgx2, hgy2]
    have hdx1_3 : ContDiff ℝ 3 (Function.uncurry (dX g (v 1))) := (dX_eq_and_contDiff (m := 3) hg (v 1)).2
    have hdy1_3 : ContDiff ℝ 3 (Function.uncurry (dY g (w 1))) := (dY_eq_and_contDiff (m := 3) hg (w 1)).2
    have hstep1 : ∀ y', fderiv ℝ (fun y'' => dX (dX g (v 1)) (v 0) x y'') y' (w 1) =
        dX (dX (dY g (w 1)) (v 1)) (v 0) x y' := by
      intro y'
      change dY (dX (dX g (v 1)) (v 0)) (w 1) x y' = _
      rw [dY_dX_comm (hdx1_3.of_le (by norm_num)) (v 0) (w 1) x y']
      have hcon : (fun x' y'' => dY (dX g (v 1)) (w 1) x' y'') = dX (dY g (w 1)) (v 1) := by
        funext x' y''; exact dY_dX_comm (hg.of_le (by norm_num)) (v 1) (w 1) x' y''
      change dX (fun x' y'' => dY (dX g (v 1)) (w 1) x' y'') (v 0) x y' = _
      rw [hcon]
    simp_rw [hstep1]
    change dY (dX (dX (dY g (w 1)) (v 1)) (v 0)) (w 0) x y = _
    have hdx_dy1_2 : ContDiff ℝ 2 (Function.uncurry (dX (dY g (w 1)) (v 1))) :=
      (dX_eq_and_contDiff (m := 2) hdy1_3 (v 1)).2
    rw [dY_dX_comm hdx_dy1_2 (v 0) (w 0) x y]
    have hcon2 : (fun x' y' => dY (dX (dY g (w 1)) (v 1)) (w 0) x' y') =
        dX (dY (dY g (w 1)) (w 0)) (v 1) := by
      funext x' y'; exact dY_dX_comm (hdy1_3.of_le (by norm_num)) (v 1) (w 0) x' y'
    change dX (fun x' y' => dY (dX (dY g (w 1)) (v 1)) (w 0) x' y') (v 0) x y = _
    rw [hcon2]; rfl

private lemma mixed_deriv_y_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E → ℝ} (hg : ContDiff ℝ 4 (Function.uncurry g))
    {M_g t : ℝ} (hMg : 0 ≤ M_g) (ht : 0 < t)
    (hbd : ∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
      ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ ≤
        M_g * t ^ (-(i : ℤ) - (j : ℤ)))
    {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (x y : E) (v : Fin i → E) :
    ‖iteratedFDeriv ℝ j (fun y' => iteratedFDeriv ℝ i (fun x' => g x' y') x v) y‖ ≤
      (M_g * t ^ (-(i : ℤ)) * ∏ a : Fin i, ‖v a‖) * t ^ (-(j : ℤ)) := by
  have hprod_v : 0 ≤ ∏ a : Fin i, ‖v a‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
  rw [mixed_deriv_comm_eval hg hi hj x y v w]
  have h1 := ContinuousMultilinearMap.le_opNorm
    ((iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x) v) w
  have h2 := ContinuousMultilinearMap.le_opNorm
    (iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x) v
  have h3 := hbd i hi j hj x y
  have hpow : t ^ (-(i : ℤ) - (j : ℤ)) = t ^ (-(i : ℤ)) * t ^ (-(j : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ ht.ne']
  have hprod_w : 0 ≤ ∏ b : Fin j, ‖w b‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hprod_v : 0 ≤ ∏ a : Fin i, ‖v a‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ‖(iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x v) w‖
      ≤ ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x v‖ * ∏ b, ‖w b‖ := h1
    _ ≤ (‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ * ∏ a, ‖v a‖) *
          ∏ b, ‖w b‖ := mul_le_mul_of_nonneg_right h2 hprod_w
    _ ≤ ((M_g * t ^ (-(i : ℤ) - (j : ℤ))) * ∏ a, ‖v a‖) * ∏ b, ‖w b‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hprod_v) hprod_w
    _ = ((M_g * t ^ (-(i : ℤ)) * ∏ a, ‖v a‖) * t ^ (-(j : ℤ))) * ∏ b, ‖w b‖ := by
        rw [hpow]; ring

private lemma norm_iteratedFDeriv_const_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) {j : ℕ} (hj : j ≤ 2) (y : E) :
    ‖iteratedFDeriv ℝ j (fun y' => c * f y') y‖ ≤ |c| * ‖iteratedFDeriv ℝ j f y‖ := by
  have heq : iteratedFDeriv ℝ j (fun y' => c * f y') y = c • iteratedFDeriv ℝ j f y := by
    change iteratedFDeriv ℝ j (c • f) y = c • iteratedFDeriv ℝ j f y
    exact iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by exact_mod_cast hj))
  rw [heq, norm_smul, Real.norm_eq_abs]

private lemma bump_mul_g_deriv_y_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φp φq : E → ℝ} {g : E → E → ℝ} {C_φ M_g t : ℝ}
    (hCφ : 0 ≤ C_φ) (hMg : 0 ≤ M_g) (ht : 0 < t)
    (hφp_s : ContDiff ℝ 2 φp) (hφq_s : ContDiff ℝ 2 φq)
    (hg_s : ContDiff ℝ 4 (Function.uncurry g))
    (hφp_bd : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k φp x‖ ≤ C_φ * t ^ (-(k : ℤ)))
    (hφq_bd : ∀ k ≤ 2, ∀ y, ‖iteratedFDeriv ℝ k φq y‖ ≤ C_φ * t ^ (-(k : ℤ)))
    (hg_bd : ∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
      ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ ≤
        M_g * t ^ (-(i : ℤ) - (j : ℤ)))
    {i : ℕ} (hi : i ≤ 2) (x : E) (v : Fin i → E) :
    ContDiff ℝ 2 (fun y' => iteratedFDeriv ℝ i (fun x' => φp x' * φq y' * g x' y') x v) ∧
      ∀ j ≤ 2, ∀ y,
        ‖iteratedFDeriv ℝ j (fun y' => iteratedFDeriv ℝ i (fun x' => φp x' * φq y' * g x' y') x v) y‖ ≤
          (16 * C_φ ^ 2 * M_g * t ^ (-(i : ℤ)) * ∏ a : Fin i, ‖v a‖) * t ^ (-(j : ℤ)) := by
  have hgx_s : ∀ y', ContDiff ℝ 2 (fun x' => g x' y') := fun y' =>
    (hg_s.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hfactor : ∀ y', iteratedFDeriv ℝ i (fun x' => φp x' * φq y' * g x' y') x v =
      φq y' * iteratedFDeriv ℝ i (fun x' => φp x' * g x' y') x v := by
    intro y'
    have heq : (fun x' => φp x' * φq y' * g x' y') = φq y' • (fun x' => φp x' * g x' y') := by
      funext x'; simp [smul_eq_mul]; ring
    rw [heq, iteratedFDeriv_const_smul_apply ((hφp_s.mul (hgx_s y')).contDiffAt.of_le (by exact_mod_cast hi))]
    rfl
  simp_rw [hfactor]
  suffices hsuff : ContDiff ℝ 2 (fun y' => iteratedFDeriv ℝ i (fun x' => φp x' * g x' y') x v) ∧
      ∀ j ≤ 2, ∀ y,
        ‖iteratedFDeriv ℝ j (fun y' => iteratedFDeriv ℝ i (fun x' => φp x' * g x' y') x v) y‖ ≤
          (4 * C_φ * M_g * t ^ (-(i : ℤ)) * ∏ a : Fin i, ‖v a‖) * t ^ (-(j : ℤ)) by
    refine ⟨hφq_s.mul hsuff.1, fun j hj y => ?_⟩
    have hmul := norm_iteratedFDeriv_mul_scale_le hφq_s hsuff.1 hCφ (by positivity) ht
      hφq_bd hsuff.2 hj y
    calc ‖iteratedFDeriv ℝ j (fun y' => φq y' * iteratedFDeriv ℝ i (fun x' => φp x' * g x' y') x v) y‖
        ≤ 4 * C_φ * (4 * C_φ * M_g * t ^ (-(i : ℤ)) * ∏ a, ‖v a‖) * t ^ (-(j : ℤ)) := hmul
      _ = (16 * C_φ ^ 2 * M_g * t ^ (-(i : ℤ)) * ∏ a, ‖v a‖) * t ^ (-(j : ℤ)) := by ring
  have hφp0 : |φp x| ≤ C_φ := by
    have h := hφp_bd 0 (by omega) x; simpa [norm_iteratedFDeriv_zero] using h
  have hφp1 : ∀ u, |fderiv ℝ φp x u| ≤ C_φ * t ^ (-1 : ℤ) * ‖u‖ := fun u => by
    have h := hφp_bd 1 (by omega) x; rw [norm_iteratedFDeriv_one] at h
    calc |fderiv ℝ φp x u| ≤ ‖fderiv ℝ φp x‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
      _ ≤ (C_φ * t ^ (-1 : ℤ)) * ‖u‖ := mul_le_mul_of_nonneg_right h (norm_nonneg u)
  have hφp2 : ∀ w : Fin 2 → E, |iteratedFDeriv ℝ 2 φp x w| ≤
      C_φ * t ^ (-2 : ℤ) * (‖w 0‖ * ‖w 1‖) := fun w => by
    have h := hφp_bd 2 le_rfl x
    have hle := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 φp x) w
    rw [Fin.prod_univ_two] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right h (by positivity))
  have h_i_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h_i_cases with rfl | rfl | rfl
  · have heq : (fun y' => iteratedFDeriv ℝ 0 (fun x' => φp x' * g x' y') x v) =
        fun y' => φp x * iteratedFDeriv ℝ 0 (fun x' => g x' y') x v := by
      funext y'; simp [iteratedFDeriv_zero_apply]
    rw [heq]
    have hg0_s := contDiff_iteratedFDeriv_x_eval hg_s (by omega) x v
    refine ⟨contDiff_const.mul hg0_s, fun j hj y => ?_⟩
    have h1 := norm_iteratedFDeriv_const_mul_le hg0_s (φp x) hj y
    have h2 := mixed_deriv_y_bound hg_s hMg ht hg_bd (by omega) hj x y v
    have h3 : |φp x| * ‖iteratedFDeriv ℝ j (fun y' => iteratedFDeriv ℝ 0 (fun x' => g x' y') x v) y‖ ≤
        C_φ * ((M_g * t ^ (-(0 : ℤ)) * ∏ a : Fin 0, ‖v a‖) * t ^ (-(j : ℤ))) :=
      mul_le_mul hφp0 h2 (norm_nonneg _) hCφ
    calc _ ≤ C_φ * ((M_g * t ^ (-(0 : ℤ)) * ∏ a : Fin 0, ‖v a‖) * t ^ (-(j : ℤ))) := h1.trans h3
      _ ≤ (4 * C_φ * M_g * t ^ (-(0 : ℤ)) * ∏ a : Fin 0, ‖v a‖) * t ^ (-(j : ℤ)) := by
          have hnn : 0 ≤ C_φ * M_g * t ^ (-(0 : ℤ)) * (∏ a : Fin 0, ‖v a‖) * t ^ (-(j : ℤ)) := by positivity
          linarith
  · have heq : (fun y' => iteratedFDeriv ℝ 1 (fun x' => φp x' * g x' y') x v) =
        fun y' => (fderiv ℝ φp x (v 0)) * iteratedFDeriv ℝ 0 (fun x' => g x' y') x ![] +
          (φp x) * iteratedFDeriv ℝ 1 (fun x' => g x' y') x v := by
      funext y'
      rw [iteratedFDeriv_one_apply, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply]
      have hmul := ((hφp_s.differentiable two_ne_zero x).hasFDerivAt).fun_mul
        (((hgx_s y').differentiable two_ne_zero x).hasFDerivAt)
      have happ := congrArg (fun L => L (v 0)) hmul.fderiv
      simpa [add_comm, mul_comm] using happ
    rw [heq]
    have hg0_s := contDiff_iteratedFDeriv_x_eval hg_s (by omega) x ![]
    have hg1_s := contDiff_iteratedFDeriv_x_eval hg_s (by omega) x v
    let f1 : E → ℝ := fun y' => fderiv ℝ φp x (v 0) * iteratedFDeriv ℝ 0 (fun x' => g x' y') x ![]
    let f2 : E → ℝ := fun y' => φp x * iteratedFDeriv ℝ 1 (fun x' => g x' y') x v
    have hf1_s : ContDiff ℝ 2 f1 := contDiff_const.mul hg0_s
    have hf2_s : ContDiff ℝ 2 f2 := contDiff_const.mul hg1_s
    refine ⟨hf1_s.add hf2_s, fun j hj y => ?_⟩
    have hj2 : ((j : ℕ) : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj
    have hadd := iteratedFDeriv_add_apply (f := f1) (g := f2) (x := y) (i := j)
      (hf1_s.contDiffAt.of_le hj2) (hf2_s.contDiffAt.of_le hj2)
    change ‖iteratedFDeriv ℝ j (f1 + f2) y‖ ≤ _
    rw [hadd]
    have ht1 : ‖iteratedFDeriv ℝ j (fun y' => fderiv ℝ φp x (v 0) *
        iteratedFDeriv ℝ 0 (fun x' => g x' y') x ![]) y‖ ≤
        (C_φ * M_g * t ^ (-1 : ℤ) * ‖v 0‖) * t ^ (-(j : ℤ)) := by
      refine (norm_iteratedFDeriv_const_mul_le hg0_s _ hj y).trans ?_
      have h2 := mixed_deriv_y_bound hg_s hMg ht hg_bd (by omega) hj x y ![]
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, Fin.prod_univ_zero] at h2
      calc |fderiv ℝ φp x (v 0)| * _ ≤ (C_φ * t ^ (-1 : ℤ) * ‖v 0‖) * (M_g * t ^ (-(j : ℤ))) :=
            mul_le_mul (hφp1 (v 0)) h2 (norm_nonneg _) (by positivity)
        _ = (C_φ * M_g * t ^ (-1 : ℤ) * ‖v 0‖) * t ^ (-(j : ℤ)) := by ring
    have ht2 : ‖iteratedFDeriv ℝ j (fun y' => φp x *
        iteratedFDeriv ℝ 1 (fun x' => g x' y') x v) y‖ ≤
        (C_φ * M_g * t ^ (-1 : ℤ) * ‖v 0‖) * t ^ (-(j : ℤ)) := by
      refine (norm_iteratedFDeriv_const_mul_le hg1_s _ hj y).trans ?_
      have h2 := mixed_deriv_y_bound hg_s hMg ht hg_bd (by omega) hj x y v
      simp only [Nat.cast_one, Fin.prod_univ_one] at h2
      calc |φp x| * _ ≤ C_φ * ((M_g * t ^ (-1 : ℤ) * ‖v 0‖) * t ^ (-(j : ℤ))) :=
            mul_le_mul hφp0 h2 (norm_nonneg _) hCφ
        _ = (C_φ * M_g * t ^ (-1 : ℤ) * ‖v 0‖) * t ^ (-(j : ℤ)) := by ring
    have hsum_le := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    simp only [Nat.cast_one, Fin.prod_univ_one]
    have hnn : 0 ≤ C_φ * M_g * t ^ (-1 : ℤ) * ‖v 0‖ * t ^ (-(j : ℤ)) := by positivity
    linarith
  · have heq : (fun y' => iteratedFDeriv ℝ 2 (fun x' => φp x' * g x' y') x v) =
        fun y' =>
          ((iteratedFDeriv ℝ 2 φp x v) * iteratedFDeriv ℝ 0 (fun x' => g x' y') x ![] +
           (fderiv ℝ φp x (v 1)) * iteratedFDeriv ℝ 1 (fun x' => g x' y') x ![v 0]) +
          ((fderiv ℝ φp x (v 0)) * iteratedFDeriv ℝ 1 (fun x' => g x' y') x ![v 1] +
           (φp x) * iteratedFDeriv ℝ 2 (fun x' => g x' y') x v) := by
      funext y'
      rw [iteratedFDeriv_two_eval_eq (hφp_s.mul (hgx_s y')) x v]
      have hinner : (fun z => fderiv ℝ (fun x' => φp x' * g x' y') z (v 1)) =
          fun z => fderiv ℝ φp z (v 1) * g z y' + φp z * dX g (v 1) z y' := by
        funext z
        have hmul := ((hφp_s.differentiable two_ne_zero z).hasFDerivAt).fun_mul
          (((hgx_s y').differentiable two_ne_zero z).hasFDerivAt)
        simpa [dX, add_comm, mul_comm] using congrArg (fun L => L (v 1)) hmul.fderiv
      rw [hinner]
      have hφp_d1 : HasFDerivAt (fun z => fderiv ℝ φp z (v 1))
          (fderiv ℝ (fun z => fderiv ℝ φp z (v 1)) x) x :=
        ((ContinuousLinearMap.apply ℝ ℝ (v 1)).contDiff.comp
          (hφp_s.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).differentiable one_ne_zero x |>.hasFDerivAt
      have hgx_d : HasFDerivAt (fun z => g z y') (fderiv ℝ (fun z => g z y') x) x :=
        ((hgx_s y').differentiable two_ne_zero x).hasFDerivAt
      have hφp_d0 : HasFDerivAt φp (fderiv ℝ φp x) x := (hφp_s.differentiable two_ne_zero x).hasFDerivAt
      have hdx1_s : ContDiff ℝ 2 (fun z => dX g (v 1) z y') :=
        ((dX_eq_and_contDiff (m := 3) hg_s (v 1)).2.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
      have hdx1_d : HasFDerivAt (fun z => dX g (v 1) z y') (fderiv ℝ (fun z => dX g (v 1) z y') x) x :=
        (hdx1_s.differentiable two_ne_zero x).hasFDerivAt
      have htot := (hφp_d1.fun_mul hgx_d).fun_add (hφp_d0.fun_mul hdx1_d)
      have happ := congrArg (fun L => L (v 0)) htot.fderiv
      have hφp2_eq : fderiv ℝ (fun z => fderiv ℝ φp z (v 1)) x (v 0) = iteratedFDeriv ℝ 2 φp x v :=
        (iteratedFDeriv_two_eval_eq hφp_s x v).symm
      have hg2_eq : fderiv ℝ (fun z => dX g (v 1) z y') x (v 0) = iteratedFDeriv ℝ 2 (fun x' => g x' y') x v :=
        (iteratedFDeriv_two_eval_eq (hgx_s y') x v).symm
      simp only [add_apply, smul_apply, smul_eq_mul,
        iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, Matrix.cons_val_zero] at happ ⊢
      rw [happ, hφp2_eq, hg2_eq]; dsimp only [dX]; ring
    rw [heq]
    have hg0_s := contDiff_iteratedFDeriv_x_eval hg_s (by omega) x ![]
    have hg10_s := contDiff_iteratedFDeriv_x_eval hg_s (by omega) x ![v 0]
    have hg11_s := contDiff_iteratedFDeriv_x_eval hg_s (by omega) x ![v 1]
    have hg2_s := contDiff_iteratedFDeriv_x_eval hg_s (by omega) x v
    let fA : E → ℝ := fun y' => iteratedFDeriv ℝ 2 φp x v * iteratedFDeriv ℝ 0 (fun x' => g x' y') x ![]
    let fB : E → ℝ := fun y' => fderiv ℝ φp x (v 1) * iteratedFDeriv ℝ 1 (fun x' => g x' y') x ![v 0]
    let fC : E → ℝ := fun y' => fderiv ℝ φp x (v 0) * iteratedFDeriv ℝ 1 (fun x' => g x' y') x ![v 1]
    let fD : E → ℝ := fun y' => φp x * iteratedFDeriv ℝ 2 (fun x' => g x' y') x v
    have hfA_s : ContDiff ℝ 2 fA := contDiff_const.mul hg0_s
    have hfB_s : ContDiff ℝ 2 fB := contDiff_const.mul hg10_s
    have hfC_s : ContDiff ℝ 2 fC := contDiff_const.mul hg11_s
    have hfD_s : ContDiff ℝ 2 fD := contDiff_const.mul hg2_s
    refine ⟨(hfA_s.add hfB_s).add (hfC_s.add hfD_s), fun j hj y => ?_⟩
    have hpow2 : t ^ (-1 : ℤ) * t ^ (-1 : ℤ) = t ^ (-2 : ℤ) := by
      rw [← zpow_add₀ ht.ne']; norm_num
    have hbA : ‖iteratedFDeriv ℝ j fA y‖ ≤ (C_φ * M_g * t ^ (-2 : ℤ) * (‖v 0‖ * ‖v 1‖)) * t ^ (-(j : ℤ)) := by
      refine (norm_iteratedFDeriv_const_mul_le hg0_s _ hj y).trans ?_
      have h2 := mixed_deriv_y_bound hg_s hMg ht hg_bd (by omega) hj x y ![]
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, Fin.prod_univ_zero] at h2
      calc _ ≤ (C_φ * t ^ (-2 : ℤ) * (‖v 0‖ * ‖v 1‖)) * (M_g * t ^ (-(j : ℤ))) :=
            mul_le_mul (hφp2 v) h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hbB : ‖iteratedFDeriv ℝ j fB y‖ ≤ (C_φ * M_g * t ^ (-2 : ℤ) * (‖v 0‖ * ‖v 1‖)) * t ^ (-(j : ℤ)) := by
      refine (norm_iteratedFDeriv_const_mul_le hg10_s _ hj y).trans ?_
      have h2 := mixed_deriv_y_bound hg_s hMg ht hg_bd (by omega) hj x y ![v 0]
      simp only [Nat.cast_one, Fin.prod_univ_one, Matrix.cons_val_zero] at h2
      calc _ ≤ (C_φ * t ^ (-1 : ℤ) * ‖v 1‖) * ((M_g * t ^ (-1 : ℤ) * ‖v 0‖) * t ^ (-(j : ℤ))) :=
            mul_le_mul (hφp1 (v 1)) h2 (norm_nonneg _) (by positivity)
        _ = (C_φ * M_g * (t ^ (-1 : ℤ) * t ^ (-1 : ℤ)) * (‖v 0‖ * ‖v 1‖)) * t ^ (-(j : ℤ)) := by ring
        _ = _ := by rw [hpow2]
    have hbC : ‖iteratedFDeriv ℝ j fC y‖ ≤ (C_φ * M_g * t ^ (-2 : ℤ) * (‖v 0‖ * ‖v 1‖)) * t ^ (-(j : ℤ)) := by
      refine (norm_iteratedFDeriv_const_mul_le hg11_s _ hj y).trans ?_
      have h2 := mixed_deriv_y_bound hg_s hMg ht hg_bd (by omega) hj x y ![v 1]
      simp only [Nat.cast_one, Fin.prod_univ_one, Matrix.cons_val_zero] at h2
      calc _ ≤ (C_φ * t ^ (-1 : ℤ) * ‖v 0‖) * ((M_g * t ^ (-1 : ℤ) * ‖v 1‖) * t ^ (-(j : ℤ))) :=
            mul_le_mul (hφp1 (v 0)) h2 (norm_nonneg _) (by positivity)
        _ = (C_φ * M_g * (t ^ (-1 : ℤ) * t ^ (-1 : ℤ)) * (‖v 0‖ * ‖v 1‖)) * t ^ (-(j : ℤ)) := by ring
        _ = _ := by rw [hpow2]
    have hbD : ‖iteratedFDeriv ℝ j fD y‖ ≤ (C_φ * M_g * t ^ (-2 : ℤ) * (‖v 0‖ * ‖v 1‖)) * t ^ (-(j : ℤ)) := by
      refine (norm_iteratedFDeriv_const_mul_le hg2_s _ hj y).trans ?_
      have h2 := mixed_deriv_y_bound hg_s hMg ht hg_bd (by omega) hj x y v
      simp only [Nat.cast_ofNat, Fin.prod_univ_two] at h2
      calc _ ≤ C_φ * ((M_g * t ^ (-2 : ℤ) * (‖v 0‖ * ‖v 1‖)) * t ^ (-(j : ℤ))) :=
            mul_le_mul hφp0 h2 (norm_nonneg _) hCφ
        _ = _ := by ring
    have hj2 : ((j : ℕ) : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj
    have hfun4 : (fun y' => (fA y' + fB y') + (fC y' + fD y')) = (fA + fB) + (fC + fD) := rfl
    change ‖iteratedFDeriv ℝ j (fun y' => (fA y' + fB y') + (fC y' + fD y')) y‖ ≤ _
    rw [hfun4, iteratedFDeriv_add_apply (f := fA + fB) (g := fC + fD) (x := y)
        ((hfA_s.add hfB_s).contDiffAt.of_le hj2) ((hfC_s.add hfD_s).contDiffAt.of_le hj2),
      iteratedFDeriv_add_apply (f := fA) (g := fB) (x := y)
        (hfA_s.contDiffAt.of_le hj2) (hfB_s.contDiffAt.of_le hj2),
      iteratedFDeriv_add_apply (f := fC) (g := fD) (x := y)
        (hfC_s.contDiffAt.of_le hj2) (hfD_s.contDiffAt.of_le hj2)]
    have htri : ‖iteratedFDeriv ℝ j fA y + iteratedFDeriv ℝ j fB y +
        (iteratedFDeriv ℝ j fC y + iteratedFDeriv ℝ j fD y)‖ ≤
        ‖iteratedFDeriv ℝ j fA y‖ + ‖iteratedFDeriv ℝ j fB y‖ +
          ‖iteratedFDeriv ℝ j fC y‖ + ‖iteratedFDeriv ℝ j fD y‖ := by
      have h1 := norm_add_le (iteratedFDeriv ℝ j fA y + iteratedFDeriv ℝ j fB y)
        (iteratedFDeriv ℝ j fC y + iteratedFDeriv ℝ j fD y)
      have h2 := norm_add_le (iteratedFDeriv ℝ j fA y) (iteratedFDeriv ℝ j fB y)
      have h3 := norm_add_le (iteratedFDeriv ℝ j fC y) (iteratedFDeriv ℝ j fD y)
      linarith
    simp only [Nat.cast_ofNat, Fin.prod_univ_two]
    linarith

private lemma iteratedFDeriv_finset_sum_apply {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (I : Finset ι) (f : ι → E → ℝ) (hf : ∀ a ∈ I, ContDiff ℝ 2 (f a))
    {i : ℕ} (hi : i ≤ 2) (x : E) :
    ContDiff ℝ 2 (fun z => ∑ a ∈ I, f a z) ∧
      iteratedFDeriv ℝ i (fun z => ∑ a ∈ I, f a z) x = ∑ a ∈ I, iteratedFDeriv ℝ i (f a) x := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using (contDiff_const : ContDiff ℝ 2 fun _ : E => (0 : ℝ)), ?_⟩
    simp only [Finset.sum_empty]
    have hfun : (fun _ : E => (0 : ℝ)) = 0 := rfl
    rw [hfun]
    exact iteratedFDeriv_eq_zero_of_eventuallyEq_zero Filter.EventuallyEq.rfl i
  | @insert a I ha ih =>
    obtain ⟨hI_s, hI_eq⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hfa := hf a (Finset.mem_insert_self a I)
    have hfun : (fun z => ∑ b ∈ insert a I, f b z) = f a + fun z => ∑ b ∈ I, f b z := by
      funext z; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact ⟨hfa.add hI_s, by
      rw [iteratedFDeriv_add_apply (hfa.contDiffAt.of_le (by exact_mod_cast hi))
        (hI_s.contDiffAt.of_le (by exact_mod_cast hi)), hI_eq]⟩

private lemma eucSigned_param_deriv {d M : ℕ} {pts : Fin M → Ed d} {ρ : ℝ} {S : Set (Ed d)}
    (hS : MeasurableSet S) {h : Ed d → Ed d → ℝ} (hh : ContDiff ℝ 4 (Function.uncurry h))
    (z_q : Ed d) {t : ℝ} (hsupp : ∀ x y, t < ‖y - z_q‖ → h x y = 0) :
    ContDiff ℝ 2 (fun x => eucSigned d M pts ρ S (h x)) ∧
      ∀ i ≤ 2, ∀ x (v : Fin i → Ed d),
        iteratedFDeriv ℝ i (fun x' => eucSigned d M pts ρ S (h x')) x v =
          eucSigned d M pts ρ S (fun y => iteratedFDeriv ℝ i (fun x' => h x' y) x v) := by
  let _ := Classical.decPred (fun p : Fin M => pts p ∈ S)
  let F_S := Finset.univ.filter (fun p : Fin M => pts p ∈ S)
  let SB : Set (Ed d) := S ∩ Metric.closedBall z_q t
  have hSB_meas : MeasurableSet SB := hS.inter measurableSet_closedBall
  have hSB_fin : volume SB ≠ ⊤ := (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_closedBall_lt_top).ne
  have hInt_eq : ∀ x, ∫ y in S, h x y ∂volume = ∫ y in SB, h x y ∂volume := by
    intro x
    rw [← setIntegral_indicator measurableSet_closedBall]
    refine setIntegral_congr_fun hS fun y _ => ?_
    by_cases hy : y ∈ Metric.closedBall z_q t
    · simp [hy]
    · have hgt : t < ‖y - z_q‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hy
      simp [Set.indicator_of_notMem hy, hsupp x y hgt]
  have hI_ft : ∀ x₀ : Ed d,
      HasFTaylorSeriesUpToOn (2 : ℕ∞) (fun x => ∫ y in SB, h x y ∂volume)
        (fun x i => ∫ y in SB, (ftaylorSeries ℝ (Function.uncurry h) (x, y) i).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℝ (Ed d) (Ed d)) ∂volume) (Metric.ball x₀ 1) := by
    intro x₀
    have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Metric.closedBall z_q t) :=
      (isCompact_closedBall x₀ 1).prod (isCompact_closedBall z_q t)
    have hexC : ∀ i : ℕ, ∃ C : ℝ, ∀ p ∈ Metric.closedBall x₀ 1 ×ˢ Metric.closedBall z_q t,
        i ≤ 2 → ‖ftaylorSeries ℝ (Function.uncurry h) p i‖ ≤ C := by
      intro i
      by_cases hi : i ≤ 2
      · have hcont : Continuous (iteratedFDeriv ℝ i (Function.uncurry h)) :=
          hh.continuous_iteratedFDeriv (by change ((i : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast (by omega : i ≤ 4))
        obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
        exact ⟨C, fun p hp _ => hC p hp⟩
      · exact ⟨0, fun _ _ h => absurd h hi⟩
    choose C hC using hexC
    have hft : HasFTaylorSeriesUpToOn (2 : ℕ∞) (Function.uncurry h)
        (ftaylorSeries ℝ (Function.uncurry h)) (Metric.ball x₀ 1 ×ˢ SB) :=
      ((contDiff_iff_ftaylorSeries.mp (hh.of_le (by norm_num : ((2 : ℕ∞) : WithTop ℕ∞) ≤ 4))).hasFTaylorSeriesUpToOn _).mono
        (Set.subset_univ _)
    exact hasFTaylorSeriesUpToOn_setIntegral_of_le_const (C := C) (μ := volume)
      Metric.isOpen_ball (TopologicalSpace.IsSeparable.of_separableSpace SB) hSB_meas hSB_fin hft
      (fun x hx y hy i hi => hC i (x, y) ⟨Metric.ball_subset_closedBall hx, hy.2⟩ (by exact_mod_cast hi))
  have hI_cd : ContDiff ℝ 2 (fun x => ∫ y in SB, h x y ∂volume) :=
    contDiff_iff_contDiffAt.mpr fun x₀ =>
      ((hI_ft x₀).contDiffOn.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)))
  have hI_deriv : ∀ i ≤ 2, ∀ x₀,
      iteratedFDeriv ℝ i (fun x => ∫ y in SB, h x y ∂volume) x₀ =
        ∫ y in SB, iteratedFDeriv ℝ i (fun x' => h x' y) x₀ ∂volume := by
    intro i hi x₀
    have hx₀ : x₀ ∈ Metric.ball x₀ 1 := Metric.mem_ball_self zero_lt_one
    rw [← iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hx₀,
      ← (hI_ft x₀).eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi)
        Metric.isOpen_ball.uniqueDiffOn hx₀]
    refine setIntegral_congr_fun hSB_meas fun y _ => ?_
    exact (iteratedFDeriv_x_eq_uncurry (m := 4) hh (by omega) x₀ y).symm
  have hsum_cd : ContDiff ℝ 2 (fun x => ∑ p ∈ F_S, h x (pts p)) :=
    (iteratedFDeriv_finset_sum_apply F_S (fun p x => h x (pts p))
      (fun p _ => (hh.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const))
      (i := 0) (by omega) 0).1
  have hF_eq : (fun x => eucSigned d M pts ρ S (h x)) =
      (fun x => ∑ p ∈ F_S, h x (pts p)) - (fun x => ρ • ∫ y in SB, h x y ∂volume) := by
    funext x; simp [eucSigned, F_S, hInt_eq x, smul_eq_mul]
  refine ⟨by rw [hF_eq]; exact hsum_cd.sub (hI_cd.const_smul ρ), fun i hi x₀ v => ?_⟩
  have hi2 : ((i : ℕ) : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hi
  have hsmul_fd : iteratedFDeriv ℝ i (fun x => ρ • ∫ y in SB, h x y ∂volume) x₀ =
      ρ • iteratedFDeriv ℝ i (fun x => ∫ y in SB, h x y ∂volume) x₀ := by
    change iteratedFDeriv ℝ i (ρ • fun x => ∫ y in SB, h x y ∂volume) x₀ = _
    exact iteratedFDeriv_const_smul_apply (hI_cd.contDiffAt.of_le hi2)
  rw [hF_eq, iteratedFDeriv_sub_apply (f := fun x => ∑ p ∈ F_S, h x (pts p))
      (g := fun x => ρ • ∫ y in SB, h x y ∂volume) (x := x₀)
      (hsum_cd.contDiffAt.of_le hi2) ((hI_cd.const_smul ρ).contDiffAt.of_le hi2),
    hsmul_fd,
    (iteratedFDeriv_finset_sum_apply F_S (fun p x => h x (pts p))
      (fun p _ => (hh.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)) hi x₀).2,
    hI_deriv i hi x₀]
  have hint_SB : IntegrableOn (fun y => iteratedFDeriv ℝ i (fun x' => h x' y) x₀) SB volume := by
    have hcont : Continuous (fun y => iteratedFDeriv ℝ i (fun x' => h x' y) x₀) := by
      have hfun : (fun y => iteratedFDeriv ℝ i (fun x' => h x' y) x₀) =
          (ContinuousMultilinearMap.compContinuousLinearMapL
            (fun _ : Fin i => ContinuousLinearMap.inl ℝ (Ed d) (Ed d))) ∘
            (iteratedFDeriv ℝ i (Function.uncurry h)) ∘ (fun y => (x₀, y)) := by
        funext y; exact iteratedFDeriv_x_eq_uncurry (m := 4) hh (by omega) x₀ y
      rw [hfun]
      exact (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin i => ContinuousLinearMap.inl ℝ (Ed d) (Ed d))).continuous.comp
        ((hh.continuous_iteratedFDeriv (by change ((i : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞); exact_mod_cast (by omega : i ≤ 4))).comp
          (continuous_const.prodMk continuous_id))
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall z_q t)).mono_set
      Set.inter_subset_right
  have heval_int : (∫ y in SB, iteratedFDeriv ℝ i (fun x' => h x' y) x₀ ∂volume) v =
      ∫ y in SB, (iteratedFDeriv ℝ i (fun x' => h x' y) x₀) v ∂volume :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => Ed d) ℝ v).integral_comp_comm hint_SB).symm
  have hint_S_eq : ∫ y in SB, (iteratedFDeriv ℝ i (fun x' => h x' y) x₀) v ∂volume =
      ∫ y in S, (iteratedFDeriv ℝ i (fun x' => h x' y) x₀) v ∂volume := by
    rw [← setIntegral_indicator measurableSet_closedBall]
    refine setIntegral_congr_fun hS fun y _ => ?_
    by_cases hy : y ∈ Metric.closedBall z_q t
    · simp [hy]
    · have hgt : t < ‖y - z_q‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hy
      have h0 : (fun x' => h x' y) = 0 := funext fun x' => hsupp x' y hgt
      have hfd0 : iteratedFDeriv ℝ i (fun x' => h x' y) x₀ = 0 := by
        rw [h0]; exact iteratedFDeriv_eq_zero_of_eventuallyEq_zero Filter.EventuallyEq.rfl i
      simp [Set.indicator_of_notMem hy, hfd0]
  simp only [sub_apply, smul_apply, sum_apply, smul_eq_mul]
  rw [heval_int, hint_S_eq]
  rfl

lemma bivSignedOffDiag_bound_of_count (d : ℕ) (hd : 2 ≤ d)
    {c_sep : ℝ} (hc_sep : 0 < c_sep) :
    ∃ C_biv > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (ρ : ℝ) (S : Set (Ed d)), MeasurableSet S →
      ∀ (zc : Ed d) (t W M_g L : ℝ),
        1 ≤ t → t ≤ W → 0 ≤ M_g → 0 ≤ L →
      (∀ (z0 : Ed d) (B : ℝ), ‖z0 - zc‖ ≤ W + t → 0 ≤ B →
        ∀ (ψ : Ed d → ℝ), ContDiff ℝ 2 ψ →
          (∀ x, t < ‖x - z0‖ → ψ x = 0) →
          (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * t ^ (-(k : ℤ))) →
          |eucSigned d M pts ρ S ψ| ≤ L * B * t ^ (d - 1)) →
      ∀ (g : Ed d → Ed d → ℝ),
        ContDiff ℝ 4 (Function.uncurry g) →
        (∀ x ∈ S, ∀ y ∈ S, (W < ‖x - zc‖ ∨ W < ‖y - zc‖ ∨ 4 * t < ‖x - y‖) → g x y = 0) →
        (∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
          ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ ≤
            M_g * t ^ (-(i : ℤ) - (j : ℤ))) →
        |bivSignedOffDiag d M pts ρ S g| ≤
          C_biv * ((W / t) ^ d * M_g * t ^ (2 * d - 2) * L ^ 2 + M_g * W ^ d) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨φ, C_pou, hC_pou_pos, hφ_s, _, hφ_supp, hφ_bd, hφ_cover⟩ := exists_smooth_pou d hd1
  let C_φ : ℝ := C_pou * (d : ℝ) ^ 2
  let C_pairs : ℝ := (2 * ((d : ℝ) + 3)) ^ d * ((12 * d + 1 : ℕ) : ℝ) ^ d
  let C_diag : ℝ := ((2 + c_sep) / c_sep) ^ d
  let C_biv : ℝ := max (C_pairs * (16 * C_φ ^ 2)) C_diag
  have hC_diag_pos : 0 < C_diag := by simp only [C_diag]; positivity
  have hC_biv_pos : 0 < C_biv := lt_of_lt_of_le hC_diag_pos (le_max_right _ _)
  refine ⟨C_biv, hC_biv_pos, fun M pts hsep ρ S hS zc t W M_g L ht1 htW hMg hL hcount g hg_s hg_supp hg_bd => ?_⟩
  have ht_pos : 0 < t := by linarith
  have hW_pos : 0 < W := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let a_s : ℝ := t / (d : ℝ)
  have has_pos : 0 < a_s := div_pos ht_pos hd_pos
  obtain ⟨G, hG_card, hG_sum, _⟩ := hφ_cover a_s W zc has_pos hW_pos
  have hG_card' : (G.card : ℝ) ≤ (2 * ((d : ℝ) + 3)) ^ d * (W / t) ^ d := by
    have hWt : 1 ≤ W / t := (one_le_div ht_pos).mpr htW
    have hrat : W / a_s = (d : ℝ) * (W / t) := by simp only [a_s]; field_simp [hd_pos.ne', ht_pos.ne']
    rw [hrat] at hG_card
    calc (G.card : ℝ) ≤ (2 * ((d : ℝ) * (W / t) + 3)) ^ d := hG_card
      _ ≤ (2 * (((d : ℝ) + 3) * (W / t))) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          nlinarith
      _ = (2 * ((d : ℝ) + 3)) ^ d * (W / t) ^ d := by rw [← mul_assoc, mul_pow]
  let bump : (Fin d → ℤ) → Ed d → ℝ := fun p x => φ (a_s⁻¹ • (x - a_s • latticePt d p))
  have hbump_s : ∀ p, ContDiff ℝ 4 (bump p) := fun p =>
    (hφ_s.of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
      ((contDiff_id.sub contDiff_const).const_smul a_s⁻¹)
  have hbump_bd : ∀ p, ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (bump p) x‖ ≤ C_φ * t ^ (-(k : ℤ)) :=
    fun p k hk x => norm_iteratedFDeriv_pou_bump_le hd1 hC_pou_pos.le hφ_s hφ_bd ht_pos p hk x
  have hbump_supp : ∀ p x, t < ‖x - a_s • latticePt d p‖ → bump p x = 0 :=
    fun p x hx => pou_bump_eq_zero_of_norm_gt hd1 hφ_supp ht_pos p hx
  let hcell : (Fin d → ℤ) → (Fin d → ℤ) → Ed d → Ed d → ℝ := fun p q x y =>
    bump p x * bump q y * g x y
  have hhcell_s : ∀ p q, ContDiff ℝ 4 (Function.uncurry (hcell p q)) := fun p q =>
    (((hbump_s p).comp contDiff_fst).mul ((hbump_s q).comp contDiff_snd)).mul hg_s
  have hg_eq_sum : ∀ x ∈ S, ∀ y ∈ S, g x y = ∑ p ∈ G, ∑ q ∈ G, hcell p q x y := by
    intro x hx y hy
    by_cases hxW : x ∈ Metric.closedBall zc W
    · by_cases hyW : y ∈ Metric.closedBall zc W
      · have h1 : ∑ p ∈ G, ∑ q ∈ G, hcell p q x y =
            (∑ p ∈ G, bump p x) * ((∑ q ∈ G, bump q y) * g x y) := by
          simp_rw [hcell, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        have hgx : ∑ p ∈ G, bump p x = 1 := hG_sum x hxW
        have hgy : ∑ q ∈ G, bump q y = 1 := hG_sum y hyW
        rw [h1, hgx, hgy, one_mul, one_mul]
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hyW
        have h0 : g x y = 0 := hg_supp x hx y hy (Or.inr (Or.inl hyW))
        simp [hcell, h0]
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hxW
      have h0 : g x y = 0 := hg_supp x hx y hy (Or.inl hxW)
      simp [hcell, h0]
  -- Integrability for expanding bivSignedOffDiag and double sum
  have hg_int_x : ∀ q : Fin M, pts q ∈ S → IntegrableOn (fun x => g x (pts q)) S volume := by
    intro q hqS
    have hcont : Continuous (fun x => g x (pts q)) :=
      hg_s.continuous.comp (continuous_id.prodMk continuous_const)
    have heq : Set.EqOn (fun x => g x (pts q))
        ((Metric.closedBall zc W).indicator (fun x => g x (pts q))) S := by
      intro x hx
      by_cases hxW : x ∈ Metric.closedBall zc W
      · simp [hxW]
      · have hgt : W < ‖x - zc‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hxW
        simp [Set.indicator_of_notMem hxW, hg_supp x hx (pts q) hqS (Or.inl hgt)]
    have hball_int : IntegrableOn (fun x => g x (pts q)) (Metric.closedBall zc W) volume :=
      hcont.continuousOn.integrableOn_compact (isCompact_closedBall zc W)
    have hind_int : Integrable ((Metric.closedBall zc W).indicator (fun x => g x (pts q))) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr hball_int
    exact hind_int.integrableOn.congr_fun heq.symm hS
  have hhcell_supp_y : ∀ p q x y, t < ‖y - a_s • latticePt d q‖ → hcell p q x y = 0 := fun p q x y hy => by
    simp [hcell, hbump_supp q y hy]
  have hhcell_supp_x : ∀ p q x y, t < ‖x - a_s • latticePt d p‖ → hcell p q x y = 0 := fun p q x y hx => by
    simp [hcell, hbump_supp p x hx]
  have hhcell_int_y : ∀ p q x, IntegrableOn (hcell p q x) S volume := fun p q x =>
    (continuous_integrable_of_ball_supp
      ((hhcell_s p q).continuous.comp (continuous_const.prodMk continuous_id))
      (a_s • latticePt d q) t (fun y hy => hhcell_supp_y p q x y hy)).integrableOn
  have hhcell_F_param : ∀ p q,
      ContDiff ℝ 2 (fun x => eucSigned d M pts ρ S (hcell p q x)) ∧
      ∀ i ≤ 2, ∀ x (v : Fin i → Ed d),
        iteratedFDeriv ℝ i (fun x' => eucSigned d M pts ρ S (hcell p q x')) x v =
          eucSigned d M pts ρ S (fun y => iteratedFDeriv ℝ i (fun x' => hcell p q x' y) x v) := fun p q =>
    eucSigned_param_deriv hS (hhcell_s p q) (a_s • latticePt d q) (hhcell_supp_y p q)
  have hhcell_int_outer : ∀ p q, IntegrableOn (fun x => ∫ y in S, hcell p q x y ∂volume) S volume := by
    intro p q
    have hcd_int : ContDiff ℝ 2 (fun x => ∫ y in S, hcell p q x y ∂volume) := by
      have h1 := (eucSigned_param_deriv (M := 0) (pts := Fin.elim0) (ρ := -1) hS (hhcell_s p q)
        (a_s • latticePt d q) (hhcell_supp_y p q)).1
      simpa [eucSigned] using h1
    exact (continuous_integrable_of_ball_supp hcd_int.continuous (a_s • latticePt d p) t fun x hx => by
      have h0 : hcell p q x = fun _ => 0 := funext fun y => hhcell_supp_x p q x y hx
      rw [h0, integral_zero]).integrableOn
  have hg_int_outer : IntegrableOn (fun x => ∫ y in S, g x y ∂volume) S volume := by
    have heq : Set.EqOn (fun x => ∫ y in S, g x y ∂volume)
        (fun x => ∑ p ∈ G, ∑ q ∈ G, ∫ y in S, hcell p q x y ∂volume) S := by
      intro x hx
      dsimp only
      rw [setIntegral_congr_fun hS (fun y hy => hg_eq_sum x hx y hy),
        integral_finsetSum G (fun p _ => integrable_finsetSum G (fun q _ => hhcell_int_y p q x))]
      exact Finset.sum_congr rfl fun p _ => integral_finsetSum G (fun q _ => hhcell_int_y p q x)
    refine IntegrableOn.congr_fun ?_ heq.symm hS
    exact integrable_finsetSum G fun p _ => integrable_finsetSum G fun q _ => hhcell_int_outer p q
  have hF_int : ∀ p q, IntegrableOn (fun x => eucSigned d M pts ρ S (hcell p q x)) S volume := fun p q =>
    (continuous_integrable_of_ball_supp (hhcell_F_param p q).1.continuous (a_s • latticePt d p) t fun x hx => by
      have h0 : hcell p q x = fun _ => 0 := funext fun y => hhcell_supp_x p q x y hx
      rw [h0, eucSigned_zero]).integrableOn
  have hiter_eq_sum : eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (g x)) =
      ∑ p ∈ G, ∑ q ∈ G, eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (hcell p q x)) := by
    have hinner : ∀ x ∈ S, eucSigned d M pts ρ S (g x) =
        ∑ p ∈ G, ∑ q ∈ G, eucSigned d M pts ρ S (hcell p q x) := by
      intro x hx
      rw [eucSigned_congr hS (fun y hy => hg_eq_sum x hx y hy),
        eucSigned_finset_sum G _ (fun p _ => integrable_finsetSum G (fun q _ => hhcell_int_y p q x))]
      exact Finset.sum_congr rfl fun p _ => eucSigned_finset_sum G _ (fun q _ => hhcell_int_y p q x)
    rw [eucSigned_congr hS hinner,
      eucSigned_finset_sum G _ (fun p _ => integrable_finsetSum G (fun q _ => hF_int p q))]
    exact Finset.sum_congr rfl fun p _ => eucSigned_finset_sum G _ (fun q _ => hF_int p q)
  -- Single cell pair bound
  have hcell_bd : ∀ p q,
      |eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (hcell p q x))| ≤
        16 * C_φ ^ 2 * M_g * t ^ (2 * d - 2) * L ^ 2 := by
    intro p q
    by_cases hpq_near : ‖a_s • latticePt d p - zc‖ ≤ W + t ∧ ‖a_s • latticePt d q - zc‖ ≤ W + t
    · let F := fun x => eucSigned d M pts ρ S (hcell p q x)
      have hF_supp : ∀ x, t < ‖x - a_s • latticePt d p‖ → F x = 0 := fun x hx => by
        have h0 : hcell p q x = fun _ => 0 := funext fun y => hhcell_supp_x p q x y hx
        simp only [F, h0, eucSigned_zero]
      have hF_deriv_bd : ∀ i ≤ 2, ∀ x,
          ‖iteratedFDeriv ℝ i F x‖ ≤
            (L * (16 * C_φ ^ 2 * M_g) * t ^ (d - 1)) * t ^ (-(i : ℤ)) := by
        intro i hi x
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
        rw [Real.norm_eq_abs, (hhcell_F_param p q).2 i hi x v]
        let ψ_xv := fun y => iteratedFDeriv ℝ i (fun x' => hcell p q x' y) x v
        have hψ_props := bump_mul_g_deriv_y_bound (by positivity) hMg ht_pos
          ((hbump_s p).of_le (by norm_num)) ((hbump_s q).of_le (by norm_num)) hg_s
          (hbump_bd p) (hbump_bd q) hg_bd hi x v
        have hψ_supp : ∀ y, t < ‖y - a_s • latticePt d q‖ → ψ_xv y = 0 := fun y hy => by
          have h0 : (fun x' => hcell p q x' y) = 0 := funext fun x' => hhcell_supp_y p q x' y hy
          simp only [ψ_xv, h0]
          rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero Filter.EventuallyEq.rfl i]
          rfl
        have hprod_nn : 0 ≤ ∏ a : Fin i, ‖v a‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
        have h1 := hcount (a_s • latticePt d q)
          (16 * C_φ ^ 2 * M_g * t ^ (-(i : ℤ)) * ∏ a : Fin i, ‖v a‖) hpq_near.2 (by positivity)
          ψ_xv hψ_props.1 hψ_supp hψ_props.2
        calc |eucSigned d M pts ρ S ψ_xv|
            ≤ L * (16 * C_φ ^ 2 * M_g * t ^ (-(i : ℤ)) * ∏ a, ‖v a‖) * t ^ (d - 1) := h1
          _ = (L * (16 * C_φ ^ 2 * M_g) * t ^ (d - 1)) * t ^ (-(i : ℤ)) * ∏ a, ‖v a‖ := by ring
      have h2 := hcount (a_s • latticePt d p) (L * (16 * C_φ ^ 2 * M_g) * t ^ (d - 1))
        hpq_near.1 (by positivity) F (hhcell_F_param p q).1 hF_supp hF_deriv_bd
      have hpow_d : t ^ (d - 1) * t ^ (d - 1) = t ^ (2 * d - 2) := by
        rw [← pow_add]; congr 1; omega
      calc |eucSigned d M pts ρ S F|
          ≤ L * (L * (16 * C_φ ^ 2 * M_g) * t ^ (d - 1)) * t ^ (d - 1) := h2
        _ = 16 * C_φ ^ 2 * M_g * (t ^ (d - 1) * t ^ (d - 1)) * L ^ 2 := by ring
        _ = 16 * C_φ ^ 2 * M_g * t ^ (2 * d - 2) * L ^ 2 := by rw [hpow_d]
    · have hS0 : ∀ x ∈ S, ∀ y ∈ S, hcell p q x y = 0 := by
        intro x hx y hy
        by_cases hxW : W < ‖x - zc‖
        · simp [hcell, hg_supp x hx y hy (Or.inl hxW)]
        · by_cases hyW : W < ‖y - zc‖
          · simp [hcell, hg_supp x hx y hy (Or.inr (Or.inl hyW))]
          · push Not at hxW hyW
            rcases not_and_or.mp hpq_near with hp_far | hq_far
            · push Not at hp_far
              have hxp : t < ‖x - a_s • latticePt d p‖ := by
                have htri : ‖a_s • latticePt d p - zc‖ ≤ ‖a_s • latticePt d p - x‖ + ‖x - zc‖ := by
                  have := norm_add_le (a_s • latticePt d p - x) (x - zc); rwa [sub_add_sub_cancel] at this
                rw [norm_sub_rev (a_s • latticePt d p) x] at htri; linarith
              simp [hcell, hbump_supp p x hxp]
            · push Not at hq_far
              have hyq : t < ‖y - a_s • latticePt d q‖ := by
                have htri : ‖a_s • latticePt d q - zc‖ ≤ ‖a_s • latticePt d q - y‖ + ‖y - zc‖ := by
                  have := norm_add_le (a_s • latticePt d q - y) (y - zc); rwa [sub_add_sub_cancel] at this
                rw [norm_sub_rev (a_s • latticePt d q) y] at htri; linarith
              simp [hcell, hbump_supp q y hyq]
      have hF0 : ∀ x ∈ S, eucSigned d M pts ρ S (hcell p q x) = 0 := fun x hx => by
        rw [eucSigned_congr hS (fun y hy => hS0 x hx y hy), eucSigned_zero]
      rw [eucSigned_congr hS hF0, eucSigned_zero, abs_zero]
      positivity
  -- Neighbor restriction for each p ∈ G
  let Nbr : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun p =>
    Fintype.piFinset fun i : Fin d => Finset.Icc (p i - (6 * d : ℤ)) (p i + (6 * d : ℤ))
  have hNbr_card : ∀ p, (Nbr p).card = (12 * d + 1) ^ d := by
    intro p
    rw [show (Nbr p).card = ∏ i : Fin d, (Finset.Icc (p i - (6 * d : ℤ)) (p i + (6 * d : ℤ))).card
      from Fintype.card_piFinset _]
    have hci : ∀ i : Fin d, (Finset.Icc (p i - (6 * d : ℤ)) (p i + (6 * d : ℤ))).card = 12 * d + 1 := by
      intro i
      rw [Int.card_Icc]
      have h1 : p i + (6 * d : ℤ) + 1 - (p i - (6 * d : ℤ)) = ((12 * d + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [h1, Int.toNat_natCast]
    simp [hci]
  have hzero_far : ∀ p ∈ G, ∀ q ∈ G, q ∉ Nbr p →
      eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (hcell p q x)) = 0 := by
    intro p _ q _ hq_not
    have hS0 : ∀ x ∈ S, ∀ y ∈ S, hcell p q x y = 0 := by
      intro x hx y hy
      by_contra hne
      have hbp : bump p x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
      have hbq : bump q y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
      have hg0 : g x y ≠ 0 := right_ne_zero_of_mul hne
      have hxp : ‖x - a_s • latticePt d p‖ ≤ t := by
        by_contra hgt; push Not at hgt; exact hbp (hbump_supp p x hgt)
      have hyq : ‖y - a_s • latticePt d q‖ ≤ t := by
        by_contra hgt; push Not at hgt; exact hbq (hbump_supp q y hgt)
      have hxy : ‖x - y‖ ≤ 4 * t := by
        by_contra hgt; push Not at hgt; exact hg0 (hg_supp x hx y hy (Or.inr (Or.inr hgt)))
      have hpq_norm : ‖a_s • latticePt d p - a_s • latticePt d q‖ ≤ 6 * t := by
        calc ‖a_s • latticePt d p - a_s • latticePt d q‖
            = ‖(a_s • latticePt d p - x) + (x - y) + (y - a_s • latticePt d q)‖ := by abel_nf
          _ ≤ ‖(a_s • latticePt d p - x) + (x - y)‖ + ‖y - a_s • latticePt d q‖ := norm_add_le _ _
          _ ≤ ‖a_s • latticePt d p - x‖ + ‖x - y‖ + ‖y - a_s • latticePt d q‖ := by
              linarith [norm_add_le (a_s • latticePt d p - x) (x - y)]
          _ = ‖x - a_s • latticePt d p‖ + ‖x - y‖ + ‖y - a_s • latticePt d q‖ := by rw [norm_sub_rev]
          _ ≤ t + 4 * t + t := by linarith
          _ = 6 * t := by ring
      apply hq_not
      rw [Fintype.mem_piFinset]
      intro i
      have hci := PiLp.norm_apply_le (a_s • latticePt d p - a_s • latticePt d q) i
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, latticePt_apply, latticePt_apply,
        smul_eq_mul, smul_eq_mul, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos has_pos] at hci
      have h6t : 6 * t = a_s * (6 * (d : ℝ)) := by simp only [a_s]; field_simp [hd_pos.ne']
      have hle : |(p i : ℝ) - (q i : ℝ)| ≤ 6 * (d : ℝ) := by
        have h1 : a_s * |(p i : ℝ) - (q i : ℝ)| ≤ a_s * (6 * (d : ℝ)) := by linarith
        exact le_of_mul_le_mul_left h1 has_pos
      rw [abs_le] at hle
      rw [Finset.mem_Icc]
      exact ⟨by exact_mod_cast (by linarith : (p i : ℝ) - 6 * (d : ℝ) ≤ (q i : ℝ)),
             by exact_mod_cast (by linarith : (q i : ℝ) ≤ (p i : ℝ) + 6 * (d : ℝ))⟩
    have hF0 : ∀ x ∈ S, eucSigned d M pts ρ S (hcell p q x) = 0 := fun x hx => by
      rw [eucSigned_congr hS (fun y hy => hS0 x hx y hy), eucSigned_zero]
    rw [eucSigned_congr hS hF0, eucSigned_zero]
  have hmain_bd : |eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (g x))| ≤
      C_pairs * (16 * C_φ ^ 2) * (W / t) ^ d * M_g * t ^ (2 * d - 2) * L ^ 2 := by
    rw [hiter_eq_sum]
    have hinner_bd : ∀ p ∈ G,
        |∑ q ∈ G, eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (hcell p q x))| ≤
          ((12 * d + 1 : ℕ) : ℝ) ^ d * (16 * C_φ ^ 2 * M_g * t ^ (2 * d - 2) * L ^ 2) := by
      intro p hp
      have hsub : ∑ q ∈ G, eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (hcell p q x)) =
          ∑ q ∈ G ∩ Nbr p, eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (hcell p q x)) := by
        rw [Finset.sum_subset Finset.inter_subset_left]
        intro q hq hnot
        exact hzero_far p hp q hq (fun hmem => hnot (Finset.mem_inter.mpr ⟨hq, hmem⟩))
      rw [hsub]
      have hcard_inter : ((G ∩ Nbr p).card : ℝ) ≤ ((12 * d + 1 : ℕ) : ℝ) ^ d := by
        have h1 : (G ∩ Nbr p).card ≤ (Nbr p).card := Finset.card_le_card Finset.inter_subset_right
        rw [hNbr_card p] at h1
        exact_mod_cast h1
      calc |∑ q ∈ G ∩ Nbr p, eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (hcell p q x))|
          ≤ ∑ q ∈ G ∩ Nbr p, |eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (hcell p q x))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ G ∩ Nbr p, (16 * C_φ ^ 2 * M_g * t ^ (2 * d - 2) * L ^ 2) :=
            Finset.sum_le_sum fun q _ => hcell_bd p q
        _ = ((G ∩ Nbr p).card : ℝ) * (16 * C_φ ^ 2 * M_g * t ^ (2 * d - 2) * L ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((12 * d + 1 : ℕ) : ℝ) ^ d * (16 * C_φ ^ 2 * M_g * t ^ (2 * d - 2) * L ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_inter (by positivity)
    calc |∑ p ∈ G, ∑ q ∈ G, eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (hcell p q x))|
        ≤ ∑ p ∈ G, |∑ q ∈ G, eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (hcell p q x))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ G, (((12 * d + 1 : ℕ) : ℝ) ^ d * (16 * C_φ ^ 2 * M_g * t ^ (2 * d - 2) * L ^ 2)) :=
          Finset.sum_le_sum hinner_bd
      _ = (G.card : ℝ) * (((12 * d + 1 : ℕ) : ℝ) ^ d * (16 * C_φ ^ 2 * M_g * t ^ (2 * d - 2) * L ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * ((d : ℝ) + 3)) ^ d * (W / t) ^ d) *
            (((12 * d + 1 : ℕ) : ℝ) ^ d * (16 * C_φ ^ 2 * M_g * t ^ (2 * d - 2) * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hG_card' (by positivity)
      _ = C_pairs * (16 * C_φ ^ 2) * (W / t) ^ d * M_g * t ^ (2 * d - 2) * L ^ 2 := by
          simp only [C_pairs]; ring
  -- Diagonal sum bound
  let _ := Classical.decPred (fun p : Fin M => pts p ∈ S)
  have hdiag_bd : |∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ S), g (pts p) (pts p)| ≤
      C_diag * M_g * W ^ d := by
    let F_S := Finset.univ.filter (fun p : Fin M => pts p ∈ S)
    let F_ball := Finset.univ.filter (fun p : Fin M => ‖pts p - zc‖ ≤ W)
    have hg_le : ∀ x y, |g x y| ≤ M_g := fun x y => by
      have h0 := hg_bd 0 (by omega) 0 (by omega) x y
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
    have hsum_inter : ∑ p ∈ F_S, g (pts p) (pts p) = ∑ p ∈ F_S ∩ F_ball, g (pts p) (pts p) := by
      rw [Finset.sum_subset Finset.inter_subset_left]
      intro p hp hnot
      have hpS : pts p ∈ S := (Finset.mem_filter.mp hp).2
      have hgt : W < ‖pts p - zc‖ := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_inter.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hle⟩⟩)
      exact hg_supp (pts p) hpS (pts p) hpS (Or.inl hgt)
    have hcard_ball : ((F_S ∩ F_ball).card : ℝ) ≤ C_diag * W ^ d := by
      have hle : ((F_S ∩ F_ball).card : ℝ) ≤ (F_ball.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have hsep_bd := separated_ball_card_le hc_sep hsep zc hW_pos
      have hW1 : 1 ≤ W := by linarith
      have hrat : (2 * W + c_sep) / c_sep ≤ ((2 + c_sep) / c_sep) * W := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc_sep]; nlinarith
      calc ((F_S ∩ F_ball).card : ℝ) ≤ (F_ball.card : ℝ) := hle
        _ ≤ ((2 * W + c_sep) / c_sep) ^ d := hsep_bd
        _ ≤ (((2 + c_sep) / c_sep) * W) ^ d := pow_le_pow_left₀ (by positivity) hrat d
        _ = C_diag * W ^ d := by rw [mul_pow]
    rw [hsum_inter]
    calc |∑ p ∈ F_S ∩ F_ball, g (pts p) (pts p)|
        ≤ ∑ p ∈ F_S ∩ F_ball, |g (pts p) (pts p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ F_S ∩ F_ball, M_g := Finset.sum_le_sum fun p _ => hg_le (pts p) (pts p)
      _ = ((F_S ∩ F_ball).card : ℝ) * M_g := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_diag * W ^ d) * M_g := mul_le_mul_of_nonneg_right hcard_ball hMg
      _ = C_diag * M_g * W ^ d := by ring
  -- Combine main term and diagonal
  have hrel := bivSignedOffDiag_add_diag (ρ := ρ) hg_int_x hg_int_outer
  have hdiff : bivSignedOffDiag d M pts ρ S g =
      eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (g x)) -
        ∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ S), g (pts p) (pts p) := by linarith
  rw [hdiff]
  have h1 : C_pairs * (16 * C_φ ^ 2) ≤ C_biv := le_max_left _ _
  have h2 : C_diag ≤ C_biv := le_max_right _ _
  have hA_le : C_pairs * (16 * C_φ ^ 2) * (W / t) ^ d * M_g * t ^ (2 * d - 2) * L ^ 2 ≤
      C_biv * ((W / t) ^ d * M_g * t ^ (2 * d - 2) * L ^ 2) := by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (W / t) ^ d * M_g * t ^ (2 * d - 2) * L ^ 2)
    linarith
  have hB_le : C_diag * M_g * W ^ d ≤ C_biv * (M_g * W ^ d) := by
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ M_g * W ^ d)
    linarith
  calc |eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (g x)) -
          ∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ S), g (pts p) (pts p)|
      ≤ |eucSigned d M pts ρ S (fun x => eucSigned d M pts ρ S (g x))| +
          |∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ S), g (pts p) (pts p)| := abs_sub _ _
    _ ≤ C_biv * ((W / t) ^ d * M_g * t ^ (2 * d - 2) * L ^ 2) + C_biv * (M_g * W ^ d) := by
        linarith [hmain_bd, hdiag_bd, hA_le, hB_le]
    _ = C_biv * ((W / t) ^ d * M_g * t ^ (2 * d - 2) * L ^ 2 + M_g * W ^ d) := by ring

theorem bivariate_kernel_bound_trunc (d : ℕ) (hd : 2 ≤ d) (K : ℕ)
    {c_sep ρ C12 : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hC12 : 0 < C12) :
    ∃ C14 > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (u : Fin K → Ed d), (∀ l, ‖u l‖ = 1) →
      ∀ (c : Fin K → ℝ) (closed : Fin K → Bool)
        (zc : Ed d) (t W M_g : ℝ),
        1 ≤ t → t ≤ W → W ≤ R_max → ‖zc‖ + 6 * W ≤ R_dom → 0 ≤ M_g →
      PolyRegion d K u c closed ⊆ Metric.closedBall zc W →
      ∀ (g : Ed d → Ed d → ℝ),
        ContDiff ℝ 4 (Function.uncurry g) →
        (∀ x y, 4 * t < ‖x - y‖ → g x y = 0) →
        (∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
          ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ ≤
            M_g * t ^ (-(i : ℤ) - (j : ℤ))) →
        |bivSignedOffDiag d M pts ρ (PolyRegion d K u c closed) g| ≤
          C14 * ((W / t) ^ d * M_g * t ^ (2 * d - 2) * (Real.log (2 * t)) ^ 2 + M_g * W ^ d) := by
  obtain ⟨C13, hC13_pos, htrunc⟩ := truncated_count_bound d hd K hc_sep hρ hC12
  obtain ⟨C_biv, hC_biv_pos, hbiv⟩ := bivSignedOffDiag_bound_of_count d hd hc_sep
  let C14 : ℝ := C_biv * max (C13 ^ 2) 1
  refine ⟨C14, by positivity, fun M pts hsep R_dom R_max hR_max hCoarse u hu c closed zc t W M_g ht1 htW hWR hdom hMg hP_sub g hg_s hg_supp hg_bd => ?_⟩
  have hlog_nn : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
  have hcount : ∀ (z0 : Ed d) (B : ℝ), ‖z0 - zc‖ ≤ W + t → 0 ≤ B →
      ∀ (ψ : Ed d → ℝ), ContDiff ℝ 2 ψ →
        (∀ x, t < ‖x - z0‖ → ψ x = 0) →
        (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * t ^ (-(k : ℤ))) →
        |eucSigned d M pts ρ (PolyRegion d K u c closed) ψ| ≤
          (C13 * Real.log (2 * t)) * B * t ^ (d - 1) := fun z0 B hz0 hB ψ hψ_s hψ_supp hψ_bd => by
    have hdom0 : ‖z0‖ + 4 * t ≤ R_dom := by
      have htri : ‖z0‖ ≤ ‖z0 - zc‖ + ‖zc‖ := by simpa using norm_add_le (z0 - zc) zc
      linarith
    have h1 := htrunc M pts hsep R_dom R_max hR_max hCoarse u hu c closed z0 t B ht1 (htW.trans hWR) hdom0 hB
      ψ hψ_s hψ_supp hψ_bd
    linarith
  have hsupp_P : ∀ x ∈ PolyRegion d K u c closed, ∀ y ∈ PolyRegion d K u c closed,
      (W < ‖x - zc‖ ∨ W < ‖y - zc‖ ∨ 4 * t < ‖x - y‖) → g x y = 0 := by
    intro x hx y hy hcond
    have hxW : ‖x - zc‖ ≤ W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hP_sub hx
    have hyW : ‖y - zc‖ ≤ W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hP_sub hy
    rcases hcond with h1 | h2 | h3
    · linarith
    · linarith
    · exact hg_supp x y h3
  have hres := hbiv M pts hsep ρ (PolyRegion d K u c closed) (measurableSet_polyRegion d K u c closed)
    zc t W M_g (C13 * Real.log (2 * t)) ht1 htW hMg (by positivity) hcount g hg_s hsupp_P hg_bd
  have hsq : (C13 * Real.log (2 * t)) ^ 2 = C13 ^ 2 * (Real.log (2 * t)) ^ 2 := mul_pow _ _ _
  rw [hsq] at hres
  have ht_pos : 0 < t := by linarith
  have hW_pos : 0 < W := by linarith
  have hM1 : C13 ^ 2 ≤ max (C13 ^ 2) 1 := le_max_left _ _
  have hM2 : (1 : ℝ) ≤ max (C13 ^ 2) 1 := le_max_right _ _
  have h1 : (W / t) ^ d * M_g * t ^ (2 * d - 2) * (C13 ^ 2 * (Real.log (2 * t)) ^ 2) ≤
      max (C13 ^ 2) 1 * ((W / t) ^ d * M_g * t ^ (2 * d - 2) * (Real.log (2 * t)) ^ 2) := by
    have := mul_le_mul_of_nonneg_right hM1 (by positivity : 0 ≤ (W / t) ^ d * M_g * t ^ (2 * d - 2) * (Real.log (2 * t)) ^ 2)
    linarith
  have h2 : M_g * W ^ d ≤ max (C13 ^ 2) 1 * (M_g * W ^ d) := by
    have := mul_le_mul_of_nonneg_right hM2 (by positivity : 0 ≤ M_g * W ^ d)
    linarith
  calc |bivSignedOffDiag d M pts ρ (PolyRegion d K u c closed) g|
      ≤ C_biv * ((W / t) ^ d * M_g * t ^ (2 * d - 2) * (C13 ^ 2 * (Real.log (2 * t)) ^ 2) + M_g * W ^ d) := hres
    _ ≤ C_biv * (max (C13 ^ 2) 1 * ((W / t) ^ d * M_g * t ^ (2 * d - 2) * (Real.log (2 * t)) ^ 2) +
          max (C13 ^ 2) 1 * (M_g * W ^ d)) := mul_le_mul_of_nonneg_left (by linarith) hC_biv_pos.le
    _ = C14 * ((W / t) ^ d * M_g * t ^ (2 * d - 2) * (Real.log (2 * t)) ^ 2 + M_g * W ^ d) := by
        simp only [C14]; ring

theorem bivariate_kernel_bound_trunc_large (d : ℕ) (hd : 2 ≤ d) (K : ℕ)
    {c_sep ρ C12 : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hC12 : 0 < C12) :
    ∃ C14 > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (u : Fin K → Ed d), (∀ l, ‖u l‖ = 1) →
      ∀ (c : Fin K → ℝ) (closed : Fin K → Bool)
        (zc : Ed d) (t W M_g : ℝ),
        1 ≤ W → W ≤ t → W ≤ R_max → ‖zc‖ + 6 * W ≤ R_dom → 0 ≤ M_g →
      PolyRegion d K u c closed ⊆ Metric.closedBall zc W →
      ∀ (g : Ed d → Ed d → ℝ),
        ContDiff ℝ 4 (Function.uncurry g) →
        (∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
          ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ ≤
            M_g * t ^ (-(i : ℤ) - (j : ℤ))) →
        |bivSignedOffDiag d M pts ρ (PolyRegion d K u c closed) g| ≤
          C14 * (M_g * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2 + M_g * W ^ d) := by
  obtain ⟨C13, hC13_pos, htrunc⟩ := truncated_count_bound d hd K hc_sep hρ hC12
  obtain ⟨C_biv, hC_biv_pos, hbiv⟩ := bivSignedOffDiag_bound_of_count d hd hc_sep
  let C14 : ℝ := C_biv * max (C13 ^ 2) 1
  refine ⟨C14, by positivity, fun M pts hsep R_dom R_max hR_max hCoarse u hu c closed zc t W M_g hW1 hWt hWR hdom hMg hP_sub g hg_s hg_bd => ?_⟩
  have hW_pos : 0 < W := by linarith
  have hlog_nn : 0 ≤ Real.log (2 * W) := Real.log_nonneg (by linarith)
  have hcount : ∀ (z0 : Ed d) (B : ℝ), ‖z0 - zc‖ ≤ W + W → 0 ≤ B →
      ∀ (ψ : Ed d → ℝ), ContDiff ℝ 2 ψ →
        (∀ x, W < ‖x - z0‖ → ψ x = 0) →
        (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * W ^ (-(k : ℤ))) →
        |eucSigned d M pts ρ (PolyRegion d K u c closed) ψ| ≤
          (C13 * Real.log (2 * W)) * B * W ^ (d - 1) := fun z0 B hz0 hB ψ hψ_s hψ_supp hψ_bd => by
    have hdom0 : ‖z0‖ + 4 * W ≤ R_dom := by
      have htri : ‖z0‖ ≤ ‖z0 - zc‖ + ‖zc‖ := by simpa using norm_add_le (z0 - zc) zc
      linarith
    have h1 := htrunc M pts hsep R_dom R_max hR_max hCoarse u hu c closed z0 W B hW1 hWR hdom0 hB
      ψ hψ_s hψ_supp hψ_bd
    linarith
  have hsupp_P : ∀ x ∈ PolyRegion d K u c closed, ∀ y ∈ PolyRegion d K u c closed,
      (W < ‖x - zc‖ ∨ W < ‖y - zc‖ ∨ 4 * W < ‖x - y‖) → g x y = 0 := by
    intro x hx y hy hcond
    have hxW : ‖x - zc‖ ≤ W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hP_sub hx
    have hyW : ‖y - zc‖ ≤ W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hP_sub hy
    have hxy : ‖x - y‖ ≤ 2 * W := by
      calc ‖x - y‖ = ‖(x - zc) + (zc - y)‖ := by abel_nf
        _ ≤ ‖x - zc‖ + ‖zc - y‖ := norm_add_le _ _
        _ = ‖x - zc‖ + ‖y - zc‖ := by rw [norm_sub_rev zc y]
        _ ≤ 2 * W := by linarith
    rcases hcond with h1 | h2 | h3 <;> linarith
  have hg_bd_W : ∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
      ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ ≤
        M_g * W ^ (-(i : ℤ) - (j : ℤ)) := fun i hi j hj x y => by
    have hpow : t ^ (-(i : ℤ) - (j : ℤ)) ≤ W ^ (-(i : ℤ) - (j : ℤ)) := by
      have heq : -(i : ℤ) - (j : ℤ) = -((i + j : ℕ) : ℤ) := by push_cast; ring
      rw [heq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hW_pos _) (pow_le_pow_left₀ hW_pos.le hWt _)
    exact (hg_bd i hi j hj x y).trans (mul_le_mul_of_nonneg_left hpow hMg)
  have hres := hbiv M pts hsep ρ (PolyRegion d K u c closed) (measurableSet_polyRegion d K u c closed)
    zc W W M_g (C13 * Real.log (2 * W)) hW1 le_rfl hMg (by positivity) hcount g hg_s hsupp_P hg_bd_W
  rw [div_self hW_pos.ne', one_pow, one_mul, mul_pow] at hres
  have hM1 : C13 ^ 2 ≤ max (C13 ^ 2) 1 := le_max_left _ _
  have hM2 : (1 : ℝ) ≤ max (C13 ^ 2) 1 := le_max_right _ _
  have h1 : M_g * W ^ (2 * d - 2) * (C13 ^ 2 * (Real.log (2 * W)) ^ 2) ≤
      max (C13 ^ 2) 1 * (M_g * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2) := by
    have := mul_le_mul_of_nonneg_right hM1 (by positivity : 0 ≤ M_g * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2)
    linarith
  have h2 : M_g * W ^ d ≤ max (C13 ^ 2) 1 * (M_g * W ^ d) := by
    have := mul_le_mul_of_nonneg_right hM2 (by positivity : 0 ≤ M_g * W ^ d)
    linarith
  calc |bivSignedOffDiag d M pts ρ (PolyRegion d K u c closed) g|
      ≤ C_biv * (M_g * W ^ (2 * d - 2) * (C13 ^ 2 * (Real.log (2 * W)) ^ 2) + M_g * W ^ d) := hres
    _ ≤ C_biv * (max (C13 ^ 2) 1 * (M_g * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2) +
          max (C13 ^ 2) 1 * (M_g * W ^ d)) := mul_le_mul_of_nonneg_left (by linarith) hC_biv_pos.le
    _ = C14 * (M_g * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2 + M_g * W ^ d) := by
        simp only [C14]; ring

theorem bivariate_kernel_bound_full (d : ℕ) (hd : 2 ≤ d)
    {c_sep C12 : ℝ} (hc_sep : 0 < c_sep) (hC12 : 0 < C12) :
    ∃ C14_full > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (ρ R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (zc : Ed d) (t W M_g : ℝ),
        1 ≤ t → t ≤ W → W ≤ R_max → ‖zc‖ + 6 * W ≤ R_dom → 0 ≤ M_g →
      ∀ (g : Ed d → Ed d → ℝ),
        ContDiff ℝ 4 (Function.uncurry g) →
        (∀ x y, (W < ‖x - zc‖ ∨ W < ‖y - zc‖ ∨ 4 * t < ‖x - y‖) → g x y = 0) →
        (∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
          ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ ≤
            M_g * t ^ (-(i : ℤ) - (j : ℤ))) →
        |bivSignedOffDiag d M pts ρ Set.univ g| ≤
          C14_full * ((W / t) ^ d * M_g * t ^ (2 * d - 2) + M_g * W ^ d) := by
  obtain ⟨C_biv, hC_biv_pos, hbiv⟩ := bivSignedOffDiag_bound_of_count d hd hc_sep
  let C14_full : ℝ := C_biv * max (C12 ^ 2) 1
  refine ⟨C14_full, by positivity, fun M pts hsep ρ R_dom R_max _hR_max hCoarse zc t W M_g ht1 htW hWR hdom hMg g hg_s hg_supp hg_bd => ?_⟩
  have hcount : ∀ (z0 : Ed d) (B : ℝ), ‖z0 - zc‖ ≤ W + t → 0 ≤ B →
      ∀ (ψ : Ed d → ℝ), ContDiff ℝ 2 ψ →
        (∀ x, t < ‖x - z0‖ → ψ x = 0) →
        (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * t ^ (-(k : ℤ))) →
        |eucSigned d M pts ρ Set.univ ψ| ≤ C12 * B * t ^ (d - 1) := fun z0 B hz0 hB ψ hψ_s hψ_supp hψ_bd => by
    have hdom0 : ‖z0‖ + 2 * t ≤ R_dom := by
      have htri : ‖z0‖ ≤ ‖z0 - zc‖ + ‖zc‖ := by simpa using norm_add_le (z0 - zc) zc
      linarith
    exact hCoarse z0 t B ht1 (htW.trans hWR) hdom0 hB ψ hψ_s (fun x hx => hψ_supp x (by linarith)) hψ_bd
  have hres := hbiv M pts hsep ρ Set.univ MeasurableSet.univ zc t W M_g C12 ht1 htW hMg hC12.le
    hcount g hg_s (fun x _ y _ hcond => hg_supp x y hcond) hg_bd
  have ht_pos : 0 < t := by linarith
  have hW_pos : 0 < W := by linarith
  have h1 : (W / t) ^ d * M_g * t ^ (2 * d - 2) * C12 ^ 2 ≤
      max (C12 ^ 2) 1 * ((W / t) ^ d * M_g * t ^ (2 * d - 2)) := by
    have := mul_le_mul_of_nonneg_right (le_max_left (C12 ^ 2) 1)
      (by positivity : 0 ≤ (W / t) ^ d * M_g * t ^ (2 * d - 2))
    linarith
  have h2 : M_g * W ^ d ≤ max (C12 ^ 2) 1 * (M_g * W ^ d) := by
    have := mul_le_mul_of_nonneg_right (le_max_right (C12 ^ 2) 1) (by positivity : 0 ≤ M_g * W ^ d)
    linarith
  calc |bivSignedOffDiag d M pts ρ Set.univ g|
      ≤ C_biv * ((W / t) ^ d * M_g * t ^ (2 * d - 2) * C12 ^ 2 + M_g * W ^ d) := hres
    _ ≤ C_biv * (max (C12 ^ 2) 1 * ((W / t) ^ d * M_g * t ^ (2 * d - 2)) +
          max (C12 ^ 2) 1 * (M_g * W ^ d)) := mul_le_mul_of_nonneg_left (by linarith) hC_biv_pos.le
    _ = C14_full * ((W / t) ^ d * M_g * t ^ (2 * d - 2) + M_g * W ^ d) := by
        simp only [C14_full]; ring

theorem bivariate_kernel_bound_full_large (d : ℕ) (hd : 2 ≤ d)
    {c_sep C12 : ℝ} (hc_sep : 0 < c_sep) (hC12 : 0 < C12) :
    ∃ C14_full > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (ρ R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (zc : Ed d) (t W M_g : ℝ),
        1 ≤ W → W ≤ t → W ≤ R_max → ‖zc‖ + 6 * W ≤ R_dom → 0 ≤ M_g →
      ∀ (g : Ed d → Ed d → ℝ),
        ContDiff ℝ 4 (Function.uncurry g) →
        (∀ x y, (W < ‖x - zc‖ ∨ W < ‖y - zc‖) → g x y = 0) →
        (∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
          ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ ≤
            M_g * t ^ (-(i : ℤ) - (j : ℤ))) →
        |bivSignedOffDiag d M pts ρ Set.univ g| ≤
          C14_full * (M_g * W ^ (2 * d - 2) + M_g * W ^ d) := by
  obtain ⟨C14_full, hC_pos, hfull⟩ := bivariate_kernel_bound_full d hd hc_sep hC12
  refine ⟨C14_full, hC_pos, fun M pts hsep ρ R_dom R_max hR_max hCoarse zc t W M_g hW1 hWt hWR hdom hMg g hg_s hg_supp hg_bd => ?_⟩
  have hW_pos : 0 < W := by linarith
  have hsupp_W : ∀ x y, (W < ‖x - zc‖ ∨ W < ‖y - zc‖ ∨ 4 * W < ‖x - y‖) → g x y = 0 := by
    intro x y hcond
    rcases hcond with h1 | h2 | h3
    · exact hg_supp x y (Or.inl h1)
    · exact hg_supp x y (Or.inr h2)
    · by_cases hx : W < ‖x - zc‖
      · exact hg_supp x y (Or.inl hx)
      · by_cases hy : W < ‖y - zc‖
        · exact hg_supp x y (Or.inr hy)
        · push Not at hx hy
          have hxy : ‖x - y‖ ≤ 2 * W := by
            calc ‖x - y‖ = ‖(x - zc) + (zc - y)‖ := by abel_nf
              _ ≤ ‖x - zc‖ + ‖zc - y‖ := norm_add_le _ _
              _ = ‖x - zc‖ + ‖y - zc‖ := by rw [norm_sub_rev zc y]
              _ ≤ 2 * W := by linarith
          linarith
  have hg_bd_W : ∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
      ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ ≤
        M_g * W ^ (-(i : ℤ) - (j : ℤ)) := fun i hi j hj x y => by
    have hpow : t ^ (-(i : ℤ) - (j : ℤ)) ≤ W ^ (-(i : ℤ) - (j : ℤ)) := by
      have heq : -(i : ℤ) - (j : ℤ) = -((i + j : ℕ) : ℤ) := by push_cast; ring
      rw [heq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hW_pos _) (pow_le_pow_left₀ hW_pos.le hWt _)
    exact (hg_bd i hi j hj x y).trans (mul_le_mul_of_nonneg_left hpow hMg)
  have hres := hfull M pts hsep ρ R_dom R_max hR_max hCoarse zc W W M_g hW1 le_rfl hWR hdom hMg g hg_s hsupp_W hg_bd_W
  rwa [div_self hW_pos.ne', one_pow, one_mul] at hres

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
