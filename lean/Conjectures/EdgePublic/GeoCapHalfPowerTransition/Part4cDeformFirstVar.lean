import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cDeformTaylor

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy hiding Amb Ed S

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

/-! ## Section 1: Set-Restriction and Symmetry Helpers for `ptsDoubleOn` -/

lemma deformK1_symm {d : ℕ} (hd : 2 ≤ d) (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) (R s : ℝ) (a b : Amb d) :
    deformK1 hd z U R s b a = deformK1 hd z U R s a b := by
  dsimp only [deformK1]
  rw [norm_sub_rev b a]
  have h1 : Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) b -
      Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) a =
      -(Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) a -
        Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) b) := by abel
  have h2 : b - a = -(a - b) := by abel
  rw [h1, h2, inner_neg_neg]

lemma ptsDoubleOn_congr_right_set {d N n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {E₁ E₂ E₂' : Set (Amb d)} (hsub : E₂' ⊆ E₂) {K : Amb d → Amb d → ℝ}
    (hzero : ∀ y₁ y₂ : S d,
      (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d) ∈ E₁ →
      (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d) ∈ E₂ →
      (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d) ∉ E₂' →
      K ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d)) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d)) = 0) :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K = ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂' K := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  unfold ptsDoubleOn; dsimp only
  have hpt : ∀ y₁ y₂ : S d, R • (y₁ : Amb d) ∈ E₁ →
      E₂.indicator (K (R • (y₁ : Amb d))) (R • (y₂ : Amb d)) =
      E₂'.indicator (K (R • (y₁ : Amb d))) (R • (y₂ : Amb d)) := fun y₁ y₂ h1 => by
    by_cases h2' : R • (y₂ : Amb d) ∈ E₂'
    · rw [Set.indicator_of_mem (hsub h2'), Set.indicator_of_mem h2']
    · by_cases h2 : R • (y₂ : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h2', hzero y₁ y₂ h1 h2 h2']
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2']
  have h1 : (∑ i : Fin n₁, ∑ j : Fin n₂,
        if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
        then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) =
      ∑ i : Fin n₁, ∑ j : Fin n₂,
        if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂'
        then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hne : pts₁ i ≠ pts₂ j
    · by_cases h1i : R • (pts₁ i : Amb d) ∈ E₁
      · by_cases h2' : R • (pts₂ j : Amb d) ∈ E₂'
        · simp [hne, h1i, h2', hsub h2']
        · by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
          · simp [hne, h1i, h2, h2', hzero (pts₁ i) (pts₂ j) h1i h2 h2']
          · simp [hne, h1i, h2, h2']
      · simp [hne, h1i]
    · simp [hne]
  have h2 : (∑ i : Fin n₁, E₁.indicator (fun a => ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₁ i : Amb d))) =
      ∑ i : Fin n₁, E₁.indicator (fun a => ∫ y : S d, E₂'.indicator (K a) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₁ i : Amb d)) :=
    Finset.sum_congr rfl fun i _ => by
      by_cases h1i : R • (pts₁ i : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem h1i, Set.indicator_of_mem h1i]
        exact integral_congr_ae (Eventually.of_forall fun y => hpt (pts₁ i) y h1i)
      · rw [Set.indicator_of_notMem h1i, Set.indicator_of_notMem h1i]
  have h3 : (∑ j : Fin n₂, E₂.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₂ j : Amb d))) =
      ∑ j : Fin n₂, E₂'.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₂ j : Amb d)) :=
    Finset.sum_congr rfl fun j _ => by
      by_cases h2' : R • (pts₂ j : Amb d) ∈ E₂'
      · rw [Set.indicator_of_mem (hsub h2'), Set.indicator_of_mem h2']
      · by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h2']
          have hz : (fun y : S d => E₁.indicator (fun a => K a (R • (pts₂ j : Amb d))) (R • (y : Amb d))) = fun _ => 0 :=
            funext fun y => by
              by_cases h1y : R • (y : Amb d) ∈ E₁
              · rw [Set.indicator_of_mem h1y, hzero y (pts₂ j) h1y h2 h2']
              · rw [Set.indicator_of_notMem h1y]
          rw [hz, integral_zero]
        · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2']
  have h4 : (∫ y₁ : S d, ∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) =
      ∫ y₁ : S d, ∫ y₂ : S d, E₁.indicator (fun a => E₂'.indicator (K a) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) :=
    integral_congr_ae (Eventually.of_forall fun y₁ => integral_congr_ae (Eventually.of_forall fun y₂ => by
      dsimp only
      by_cases h1y : R • (y₁ : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem h1y, Set.indicator_of_mem h1y]; exact hpt y₁ y₂ h1y
      · rw [Set.indicator_of_notMem h1y, Set.indicator_of_notMem h1y]))
  rw [h1, h2, h3, h4]

lemma ptsDoubleOn_swap_sets_of_symm {d N n : ℕ} {pts : Fin n → S d}
    {E₁ E₂ : Set (Amb d)}
    {K : Amb d → Amb d → ℝ} (hK_symm : ∀ a b, K b a = K a b)
    (hint : Integrable (Function.uncurry fun y₁ y₂ : S d =>
      E₁.indicator (fun a => E₂.indicator (K a) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d)))
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d))) ((sigma d).prod (sigma d))) :
    ptsDoubleOn d N n n pts pts E₂ E₁ K = ptsDoubleOn d N n n pts pts E₁ E₂ K := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  unfold ptsDoubleOn; dsimp only
  have h1 : (∑ i : Fin n, ∑ j : Fin n, if pts i ≠ pts j ∧ R • (pts i : Amb d) ∈ E₂ ∧ R • (pts j : Amb d) ∈ E₁
        then K (R • (pts i : Amb d)) (R • (pts j : Amb d)) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if pts i ≠ pts j ∧ R • (pts i : Amb d) ∈ E₁ ∧ R • (pts j : Amb d) ∈ E₂
        then K (R • (pts i : Amb d)) (R • (pts j : Amb d)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hcond : (pts j ≠ pts i ∧ R • (pts j : Amb d) ∈ E₂ ∧ R • (pts i : Amb d) ∈ E₁) ↔
        (pts i ≠ pts j ∧ R • (pts i : Amb d) ∈ E₁ ∧ R • (pts j : Amb d) ∈ E₂) :=
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    by_cases ha : pts j ≠ pts i ∧ R • (pts j : Amb d) ∈ E₂ ∧ R • (pts i : Amb d) ∈ E₁
    · exact (ite_eq_left_iff.mpr (fun h => absurd ha h)).trans
        ((hK_symm _ _).trans (ite_eq_left_iff.mpr (fun h => absurd (hcond.mp ha) h)).symm)
    · have hb : ¬(pts i ≠ pts j ∧ R • (pts i : Amb d) ∈ E₁ ∧ R • (pts j : Amb d) ∈ E₂) :=
        fun h => ha (hcond.mpr h)
      simp only [ha, hb, ite_false]
  have h2 : (∑ i : Fin n, E₂.indicator (fun a => ∫ y : S d, E₁.indicator (K a) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts i : Amb d))) =
      ∑ j : Fin n, E₂.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts j : Amb d)) :=
    Finset.sum_congr rfl fun i _ => by
      by_cases hi : R • (pts i : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; by_cases hy : R • (y : Amb d) ∈ E₁
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hK_symm]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]
  have h3 : (∑ j : Fin n, E₁.indicator (fun b => ∫ y : S d, E₂.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts j : Amb d))) =
      ∑ i : Fin n, E₁.indicator (fun a => ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts i : Amb d)) :=
    Finset.sum_congr rfl fun i _ => by
      by_cases hi : R • (pts i : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; by_cases hy : R • (y : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hK_symm]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]
  have h4 : (∫ y₁ : S d, ∫ y₂ : S d, E₂.indicator (fun a => E₁.indicator (K a) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) =
      ∫ y₁ : S d, ∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) := by
    rw [MeasureTheory.integral_integral_swap hint]
    refine integral_congr_ae (Eventually.of_forall fun y₂ => integral_congr_ae (Eventually.of_forall fun y₁ => ?_))
    dsimp only
    by_cases h1 : R • (y₁ : Amb d) ∈ E₁
    · by_cases h2 : R • (y₂ : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h2, Set.indicator_of_mem h1, hK_symm]
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h2]
    · by_cases h2 : R • (y₂ : Amb d) ∈ E₂
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [h1, h2, h3, h4]; ring

lemma ptsDoubleOn_disjoint_union_left {d N n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {A B E₂ : Set (Amb d)} (hdisj : Disjoint A B) {K : Amb d → Amb d → ℝ} {R : ℝ}
    (hintA : ∀ b : S d, Integrable (fun a : S d => A.indicator (fun x => K x (R • (b : Amb d))) (R • (a : Amb d))) (sigma d))
    (hintB : ∀ b : S d, Integrable (fun a : S d => B.indicator (fun x => K x (R • (b : Amb d))) (R • (a : Amb d))) (sigma d))
    (hintAB : Integrable (fun y₁ : S d => A.indicator (fun a => ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d)) (R • (y₁ : Amb d))) (sigma d))
    (hintBA : Integrable (fun y₁ : S d => B.indicator (fun a => ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d)) (R • (y₁ : Amb d))) (sigma d))
    (hR_eq : R = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ (A ∪ B) E₂ K =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ A E₂ K + ptsDoubleOn d N n₁ n₂ pts₁ pts₂ B E₂ K := by
  subst hR_eq
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hnot : ∀ x : Amb d, x ∈ A → x ∉ B := fun x hx hB => Set.disjoint_left.mp hdisj hx hB
  have h1 : (∑ i : Fin n₁, ∑ j : Fin n₂, if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ A ∪ B ∧ R • (pts₂ j : Amb d) ∈ E₂
        then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) =
      (∑ i : Fin n₁, ∑ j : Fin n₂, if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ A ∧ R • (pts₂ j : Amb d) ∈ E₂
        then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) +
      (∑ i : Fin n₁, ∑ j : Fin n₂, if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ B ∧ R • (pts₂ j : Amb d) ∈ E₂
        then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hA : R • (pts₁ i : Amb d) ∈ A
    · have hB := hnot _ hA; simp [hA, hB]
    · by_cases hB : R • (pts₁ i : Amb d) ∈ B <;> simp [hA, hB]
  have h2 : (∑ i : Fin n₁, (A ∪ B).indicator (fun a => ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₁ i : Amb d))) =
      (∑ i : Fin n₁, A.indicator (fun a => ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₁ i : Amb d))) +
      (∑ i : Fin n₁, B.indicator (fun a => ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₁ i : Amb d))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    exact congr_fun (Set.indicator_union_of_disjoint hdisj _) _
  have h3 : (∑ j : Fin n₂, E₂.indicator (fun b => ∫ y : S d, (A ∪ B).indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₂ j : Amb d))) =
      (∑ j : Fin n₂, E₂.indicator (fun b => ∫ y : S d, A.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₂ j : Amb d))) +
      (∑ j : Fin n₂, E₂.indicator (fun b => ∫ y : S d, B.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₂ j : Amb d))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj, Set.indicator_of_mem hj]
      have hind : (fun y : S d => (A ∪ B).indicator (fun a => K a (R • (pts₂ j : Amb d))) (R • (y : Amb d))) =
          fun y : S d => A.indicator (fun a => K a (R • (pts₂ j : Amb d))) (R • (y : Amb d)) +
            B.indicator (fun a => K a (R • (pts₂ j : Amb d))) (R • (y : Amb d)) :=
        funext fun y => congr_fun (Set.indicator_union_of_disjoint hdisj _) _
      rw [hind, integral_add (hintA (pts₂ j)) (hintB (pts₂ j))]
    · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem hj, Set.indicator_of_notMem hj, add_zero]
  have h4 : (∫ y₁ : S d, ∫ y₂ : S d, (A ∪ B).indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) =
      (∫ y₁ : S d, ∫ y₂ : S d, A.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) +
      (∫ y₁ : S d, ∫ y₂ : S d, B.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) := by
    have hpull : ∀ (S_0 : Set (Amb d)) (y₁ : S d),
        (∫ y₂ : S d, S_0.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d)) =
        S_0.indicator (fun a => ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d)) (R • (y₁ : Amb d)) :=
      fun S_0 y₁ => by
        by_cases hy : R • (y₁ : Amb d) ∈ S_0
        · simp only [Set.indicator_of_mem hy]
        · simp only [Set.indicator_of_notMem hy, integral_zero]
    simp_rw [hpull]
    have hind : (fun y₁ : S d => (A ∪ B).indicator (fun a => ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d))
          (R • (y₁ : Amb d))) =
        fun y₁ : S d => A.indicator (fun a => ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d)) (R • (y₁ : Amb d)) +
          B.indicator (fun a => ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d)) (R • (y₁ : Amb d)) :=
      funext fun y₁ => congr_fun (Set.indicator_union_of_disjoint hdisj _) _
    rw [hind, integral_add hintAB hintBA]
  have hcombine : ∀ a1 a2 b1 b2 c1 c2 d1 d2 : ℝ,
      (a1 + a2) - (N : ℝ) * (b1 + b2) - (N : ℝ) * (c1 + c2) + (N : ℝ) ^ 2 * (d1 + d2) =
      (a1 - (N : ℝ) * b1 - (N : ℝ) * c1 + (N : ℝ) ^ 2 * d1) +
      (a2 - (N : ℝ) * b2 - (N : ℝ) * c2 + (N : ℝ) ^ 2 * d2) := fun _ _ _ _ _ _ _ _ => by ring
  unfold ptsDoubleOn; dsimp only
  change _ - _ - _ + _ = _
  rw [← hcombine]
  congr 1; congr 1; congr 1
  · convert h1 using 4
  · exact congrArg ((N : ℝ) * ·) h2
  · exact congrArg ((N : ℝ) * ·) h3
  · exact congrArg ((N : ℝ) ^ 2 * ·) h4

lemma ptsDoubleOn_disjoint_union_symm {d N n : ℕ} {pts : Fin n → S d}
    {A B : Set (Amb d)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hdisj : Disjoint A B)
    {K : Amb d → Amb d → ℝ} (hK_symm : ∀ a b, K b a = K a b)
    (hint : ∀ {E₁ E₂ : Set (Amb d)}, MeasurableSet E₁ → MeasurableSet E₂ → E₁ ⊆ A ∪ B → E₂ ⊆ A ∪ B →
      (∀ a : S d, Integrable (fun b : S d => E₂.indicator (K ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (a : Amb d)))
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (b : Amb d))) (sigma d)) ∧
      (∀ b : S d, Integrable (fun a : S d => E₁.indicator (fun x => K x ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (b : Amb d)))
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (a : Amb d))) (sigma d)) ∧
      Integrable (fun p : S d × S d =>
        E₁.indicator (fun a => E₂.indicator (K a) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 : Amb d)))
          ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.1 : Amb d))) ((sigma d).prod (sigma d))) :
    ptsDoubleOn d N n n pts pts (A ∪ B) (A ∪ B) K =
      ptsDoubleOn d N n n pts pts A A K + ptsDoubleOn d N n n pts pts B B K +
        2 * ptsDoubleOn d N n n pts pts A B K := by
  have hAB_m : MeasurableSet (A ∪ B) := hA.union hB
  have hpull_int : ∀ {E₁ E₂ : Set (Amb d)}, MeasurableSet E₁ → MeasurableSet E₂ → E₁ ⊆ A ∪ B → E₂ ⊆ A ∪ B →
      Integrable (fun y₁ : S d => E₁.indicator (fun a => ∫ y₂ : S d, E₂.indicator (K a) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d)) ∂(sigma d))
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d))) (sigma d) := fun {E₁ E₂} h1 h2 hs1 hs2 =>
    (hint h1 h2 hs1 hs2).2.2.integral_prod_left.congr (Eventually.of_forall fun y₁ => by
      dsimp only; by_cases hy : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d) ∈ E₁
      · simp only [Set.indicator_of_mem hy]
      · simp only [Set.indicator_of_notMem hy, integral_zero])
  have h1 := ptsDoubleOn_disjoint_union_left (pts₁ := pts) (pts₂ := pts) (E₂ := A ∪ B) hdisj
    (hint hA hAB_m Set.subset_union_left subset_rfl).2.1
    (hint hB hAB_m Set.subset_union_right subset_rfl).2.1
    (hpull_int hA hAB_m Set.subset_union_left subset_rfl)
    (hpull_int hB hAB_m Set.subset_union_right subset_rfl)
    rfl
  have hswapA := ptsDoubleOn_swap_sets_of_symm (pts := pts) hK_symm
    (hint hA hAB_m Set.subset_union_left subset_rfl).2.2
  have hswapB := ptsDoubleOn_swap_sets_of_symm (pts := pts) hK_symm
    (hint hB hAB_m Set.subset_union_right subset_rfl).2.2
  have h2 := ptsDoubleOn_disjoint_union_left (pts₁ := pts) (pts₂ := pts) (E₂ := A) hdisj
    (hint hA hA Set.subset_union_left Set.subset_union_left).2.1
    (hint hB hA Set.subset_union_right Set.subset_union_left).2.1
    (hpull_int hA hA Set.subset_union_left Set.subset_union_left)
    (hpull_int hB hA Set.subset_union_right Set.subset_union_left)
    rfl
  have h3 := ptsDoubleOn_disjoint_union_left (pts₁ := pts) (pts₂ := pts) (E₂ := B) hdisj
    (hint hA hB Set.subset_union_left Set.subset_union_right).2.1
    (hint hB hB Set.subset_union_right Set.subset_union_right).2.1
    (hpull_int hA hB Set.subset_union_left Set.subset_union_right)
    (hpull_int hB hB Set.subset_union_right Set.subset_union_right)
    rfl
  have hswapAB := ptsDoubleOn_swap_sets_of_symm (pts := pts) hK_symm
    (hint hA hB Set.subset_union_left Set.subset_union_right).2.2
  linarith

/-! ## Section 2: Full-Ball and Thin-Shell First-Variation Bounds for `deformK1` -/

private lemma deformK1_split_and_bounds {d N : ℕ} (hd : 2 ≤ d) {s : ℝ} (hsd : s < (d : ℝ))
    (hN : 2 ≤ N) {x : Fin N → S d} {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d}
    (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {W C_ker : ℝ} (hW1 : 1 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hD_meas : MeasurableSet (eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W))
    (hC_ker : 1 ≤ C_ker) (m_ord : ℕ)
    (hker : ∀ {r : ℝ}, 1 ≤ r → r ≤ 32 * W →
      let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      let χ_B : Amb d → ℝ := fun y => stressChi (‖y - R • z‖ / (2 * W))
      let H1 : Amb d → Amb d → ℝ := fun a b => χ_B a * χ_B b * shellBump (‖a - b‖ / r) * deformK1 hd z U R s a b
      ContDiff ℝ ((2 * m_ord : ℕ) : WithTop ℕ∞) (Function.uncurry H1) ∧
      (∀ a b : Amb d, ‖a - R • z‖ ≤ 4 * W → ‖b - R • z‖ ≤ 4 * W → a ≠ b →
        |deformK1 hd z U R s a b| ≤ C_ker * ‖a - b‖ ^ (-s))) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let D : Set (Amb d) := eaBall d z U R W
    let K_1 : Amb d → Amb d → ℝ := deformK1 hd z U R s
    let K_1_D : Amb d → Amb d → ℝ := fun a b => if a ∈ D ∧ b ∈ D then K_1 a b else 0
    let K1_sh : Amb d → Amb d → ℝ := fun a b => stressChi ‖a - b‖ * K_1_D a b
    let H1_k : ℕ → Amb d → Amb d → ℝ := fun k a b =>
      stressChi (‖a - R • z‖ / (2 * W)) * stressChi (‖b - R • z‖ / (2 * W)) *
        shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1)) * K_1 a b
    Measurable (Function.uncurry K_1_D) ∧
    (∀ a b : Amb d, |K_1_D a b| ≤ C_ker * ‖a - b‖ ^ (-s)) ∧
    (∀ {E₁ E₂ : Set (Amb d)}, MeasurableSet E₁ → MeasurableSet E₂ → E₁ ⊆ D → E₂ ⊆ D →
      ptsDoubleOn d N N N x x E₁ E₂ K_1 =
        ptsDoubleOn d N N N x x E₁ E₂ K1_sh +
        ∑ k ∈ Finset.range (dyadicN W), ptsDoubleOn d N N N x x E₁ E₂ (H1_k k)) := by
  intro R D K_1 K_1_D K1_sh H1_k
  have hR : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hD_dist : ∀ y ∈ D, ‖y - R • z‖ ≤ 2 * W := fun y hy => eaBall_dist_le hd hz hUz hR hW_le_cea hy
  have hK1D_meas : Measurable (Function.uncurry K_1_D) := by
    have hv_m : Measurable (fun a : Amb d => if a ∈ D then Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) a else 0) := by
      have hcd_v := Part4bGeomOps.eaDeformVec_contDiffOn hd hz hUz hR (rankTwoAmb d hd U)
      have hsub_o : D ⊆ Metric.ball (R • z) (Part4aEqualAreaAndDiv.c_ea' d * R) := fun y hy => by
        rw [Metric.mem_ball, dist_eq_norm]; nlinarith [hD_dist y hy, hWR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
      have hmeas_v : Measurable (Set.indicator D (Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U))) :=
        measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball hD_meas hsub_o hcd_v.continuousOn
      have hfeq : (fun a : Amb d => if a ∈ D then Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) a else 0) =
          Set.indicator D (Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U)) := by
        ext a; by_cases ha : a ∈ D <;> simp [ha]
      rw [hfeq]; exact hmeas_v
    have heq : Function.uncurry K_1_D = fun q : Amb d × Amb d => if q ∈ D ×ˢ D then
        -s * ‖q.1 - q.2‖ ^ (-s - 2) *
          ⟪(if q.1 ∈ D then Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) q.1 else 0) -
            (if q.2 ∈ D then Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) q.2 else 0),
            q.1 - q.2⟫_ℝ else 0 := by
      ext ⟨a, b⟩; by_cases h : a ∈ D ∧ b ∈ D <;> simp [K_1_D, K_1, deformK1, h]
    rw [heq]
    refine Measurable.ite (hD_meas.prod hD_meas) ?_ measurable_const
    exact (measurable_const.mul ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s - 2))).mul
      (((hv_m.comp measurable_fst).sub (hv_m.comp measurable_snd)).inner (continuous_fst.sub continuous_snd).measurable)
  have hK1_dom : ∀ a b : Amb d, |K_1_D a b| ≤ C_ker * ‖a - b‖ ^ (-s) := fun a b => by
    dsimp only [K_1_D]; split_ifs with h
    · by_cases hab : a = b
      · subst hab; simp [K_1, deformK1]; positivity
      · exact (hker le_rfl (by linarith [hW1])).2 a b (by linarith [hD_dist a h.1]) (by linarith [hD_dist b h.2]) hab
    · rw [abs_zero]; positivity
  refine ⟨hK1D_meas, hK1_dom, fun {E₁ E₂} hE₁ hE₂ hsub1 hsub2 => ?_⟩
  set K_dy : ℕ := dyadicN W
  have hKsh_m : Measurable (Function.uncurry K1_sh) :=
    (stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul hK1D_meas
  have hsh_int := integrable_riesz_prod_sigma (N := N) hd hN hsd hE₁ hE₂ (K := K1_sh) (M := C_ker) hKsh_m (by linarith [hC_ker]) fun a b => by
    dsimp only [K1_sh]; rw [abs_mul, abs_of_nonneg (stressChi_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (stressChi_le_one _) (abs_nonneg _)).trans (by rw [one_mul]; exact hK1_dom a b)
  have hHk_cont : ∀ k ∈ Finset.range K_dy, Continuous (Function.uncurry (H1_k k)) := fun k hk => by
    have hrk1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have hrk32 : (2 : ℝ) ^ (k + 1) ≤ 32 * W :=
      (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hk)).trans (dyadicN_le hW1)
    exact (hker hrk1 hrk32).1.continuous
  have hsum_int := integrable_cont_prod_sigma (N := N) hE₁ hE₂
    (K := fun a b => ∑ k ∈ Finset.range K_dy, H1_k k a b) (continuous_finsetSum _ hHk_cont)
  have hcongr : ptsDoubleOn d N N N x x E₁ E₂ K_1 =
      ptsDoubleOn d N N N x x E₁ E₂ (fun a b => K1_sh a b + ∑ k ∈ Finset.range K_dy, H1_k k a b) := by
    refine ptsDoubleOn_congr (fun y₁ y₂ h1 h2 _ => ?_) hd
    have h1D := hsub1 h1; have h2D := hsub2 h2
    have hχ1 : stressChi (‖R • (y₁ : Amb d) - R • z‖ / (2 * W)) = 1 :=
      stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (hD_dist _ h1D))
    have hχ2 : stressChi (‖R • (y₂ : Amb d) - R • z‖ / (2 * W)) = 1 :=
      stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (hD_dist _ h2D))
    have h4W : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 4 * W := by
      have htri := norm_add_le (R • (y₁ : Amb d) - R • z) (R • z - R • (y₂ : Amb d))
      rw [norm_sub_rev (R • z)] at htri; simp only [sub_add_sub_cancel] at htri
      linarith only [htri, hD_dist _ h1D, hD_dist _ h2D]
    have htele : stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ +
        ∑ k ∈ Finset.range K_dy, shellBump (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 : ℝ) ^ (k + 1)) = 1 := by
      have h1' := shellBump_telescoping ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ K_dy
      have h2' : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 : ℝ) ^ K_dy) = 1 :=
        stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (h4W.trans (dyadicN_ge hW1)))
      linarith only [h1', h2']
    change K_1 (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
      K1_sh (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) + ∑ k ∈ Finset.range K_dy, H1_k k (R • (y₁ : Amb d)) (R • (y₂ : Amb d))
    dsimp only [K1_sh, K_1_D, H1_k]
    split_ifs with hcond
    swap; · exact absurd ⟨h1D, h2D⟩ hcond
    simp_rw [hχ1, hχ2, one_mul]
    rw [← Finset.sum_mul, ← add_mul, htele, one_mul]
  rw [hcongr, ptsDoubleOn_add (K₁ := K1_sh) (K₂ := fun a b => ∑ k ∈ Finset.range K_dy, H1_k k a b)
      (fun i => hsh_int.1 (x i)) (fun i => hsum_int.1 (x i))
      (fun j => hsh_int.2.1 (x j)) (fun j => hsum_int.2.1 (x j)) hsh_int.2.2 hsum_int.2.2,
    ptsDoubleOn_finset_sum_cont hE₁ hE₂ (Finset.range K_dy) H1_k hHk_cont]

private lemma deformK1_thin_short_bound {d N : ℕ} (hd : 2 ≤ d) {s c_sep : ℝ}
    (hc_sep : 0 < c_sep) (hN : 2 ≤ N)
    {x : Fin N → S d} (hsep_all : ∀ i j : Fin N, i ≠ j → c_sep ≤ ‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (x i : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (x j : Amb d)‖)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W δ a_exp C_ker C_short C_bp C_tsp : ℝ}
    (hW1 : 1 ≤ W) (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hδ : |δ| ≤ deformDelta0 d hd)
    (hD_meas : MeasurableSet (eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W))
    (hB_meas : MeasurableSet (deformPiece d hd z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W δ))
    (hC_ker : 1 ≤ C_ker) (hC_short : 0 < C_short)
    (hC_bp : 0 < C_bp) (hC_tsp : 0 < C_tsp)
    (hshort_bd : ∀ {n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d} {E₁ E₂ : Set (Amb d)},
      MeasurableSet E₁ → MeasurableSet E₂ → ∀ {M₁ M₂ V₁ M_sh : ℝ},
      0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ V₁ → 0 ≤ M_sh → ∀ {K_sh : Amb d → Amb d → ℝ},
      let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      (∀ y₁ y₂ : S d, R • (y₁ : Amb d) ∈ E₁ → R • (y₂ : Amb d) ∈ E₂ → y₁ ≠ y₂ →
        |K_sh (R • (y₁ : Amb d)) (R • (y₂ : Amb d))| ≤ M_sh * shortRieszK s (R • (y₁ : Amb d) - R • (y₂ : Amb d))) →
      (∀ i j : Fin n₁, i ≠ j → R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₁ j : Amb d) ∈ E₁ → c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖) →
      (∀ i j : Fin n₂, i ≠ j → R • (pts₂ i : Amb d) ∈ E₂ → R • (pts₂ j : Amb d) ∈ E₂ → c_sep ≤ ‖R • (pts₂ i : Amb d) - R • (pts₂ j : Amb d)‖) →
      (∀ i : Fin n₁, ∀ j : Fin n₂, pts₁ i ≠ pts₂ j → R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₂ j : Amb d) ∈ E₂ → c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)‖) →
      ((Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁)).card : ℝ) ≤ M₁ →
      ((Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂)).card : ℝ) ≤ M₂ →
      (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ E₁} ≤ V₁ →
      |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K_sh| ≤ C_short * M_sh * (M₁ + M₂ + V₁))
    (htsp : ∀ (W r δ : ℝ) (F : Finset (Ed d)), 0 < W → 0 < r → r ≤ 4 * W → 0 ≤ δ → δ ≤ 1 / 2 →
      (∀ u ∈ F, (1 - δ) * W ≤ ‖u‖ ∧ ‖u‖ ≤ W) → (∀ a ∈ F, ∀ b ∈ F, a ≠ b → r ≤ ‖a - b‖) →
      (F.card : ℝ) ≤ C_tsp * (δ + r / W) * (W / r) ^ d)
    {E₂ : Set (Amb d)} (hE₂_meas : MeasurableSet E₂)
    (hE₂_sub : E₂ ⊆ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W)
    (hcard_D : ((Finset.univ.filter (fun i : Fin N => (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (x i : Amb d) ∈
      eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W)).card : ℝ) ≤ C_bp * (1 / min (c_sep / 2) 1) ^ d * W ^ d)
    (hvol_D : (N : ℝ) * (sigma d).real {y : S d | (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) ∈
      eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W} ≤ (sphereArea d)⁻¹ * volume.real (Metric.closedBall (0 : Ed d) 1) * W ^ d)
    {K1_sh : Amb d → Amb d → ℝ}
    (hK1_zero : ∀ a b : Amb d, 2 ≤ ‖a - b‖ → K1_sh a b = 0)
    (hdom_sh : ∀ y₁ y₂ : S d,
      (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d) ∈ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W →
      (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d) ∈ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W →
      y₁ ≠ y₂ → |K1_sh ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d)) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d))| ≤
        C_ker * shortRieszK s ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d))) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let D : Set (Amb d) := eaBall d z U R W
    let B : Set (Amb d) := deformPiece d hd z U R W δ
    let r0 : ℝ := min (c_sep / 2) 1
    let vol1 : ℝ := volume.real (Metric.closedBall (0 : Ed d) 1)
    let C_vol : ℝ := (sphereArea d)⁻¹ * vol1
    let C_tvol : ℝ := (sphereArea d)⁻¹ * (d : ℝ) * vol1
    let C_card : ℝ := C_bp * (1 / r0) ^ d
    let C_tcard : ℝ := C_tsp * (1 / r0) ^ d
    |ptsDoubleOn d N N N x x (D \ B) E₂ K1_sh| ≤
      C_short * C_ker * max (6 * C_tcard + C_tvol) (16 * (2 * C_card + C_vol)) *
        (|δ| * W ^ d + energyErr d a_exp W) := by
  intro R D B r0 vol1 C_vol C_tvol C_card C_tcard
  have hR : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hδ_half : |δ| ≤ 1 / 2 := (hδ.trans (deformDelta0_spec hd).2.1).trans (by norm_num)
  have hDB_thin : ∀ y ∈ D \ B, y ∈ D ∧ (1 - |δ|) * W ≤ ‖Part4aEqualAreaAndDiv.eaChartInv d z U R y‖ := fun y hy =>
    eaBall_sdiff_deformPiece_thin hd hz hUz hR hW_pos.le hW_le_cea hy
  have hWd1_le_err : W ^ ((d : ℝ) - 1) ≤ energyErr d a_exp W := by
    unfold energyErr; exact le_mul_of_one_le_right (by positivity) (dyadicJ_ge_one a_exp W)
  have hErr_nn : 0 ≤ energyErr d a_exp W := le_trans (by positivity) hWd1_le_err
  have hinj_x : Function.Injective x := fun i j hij => by
    by_contra hne; have hs := hsep_all i j hne; rw [hij, sub_self, norm_zero] at hs; linarith only [hs, hc_sep]
  have hcard_DB : ((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D \ B)).card : ℝ) ≤
      C_tcard * (|δ| * W ^ d + W ^ ((d : ℝ) - 1)) := by
    let I_f := Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D \ B)
    let uOf : Fin N → Ed d := fun i => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (x i : Amb d))
    let F_u : Finset (Ed d) := I_f.image uOf
    have hIu : ∀ i ∈ I_f, (1 - |δ|) * W ≤ ‖uOf i‖ ∧ ‖uOf i‖ ≤ W ∧
        Part4aEqualAreaAndDiv.eaChart d z U R (uOf i) = R • (x i : Amb d) := fun i hi => by
      have hmem := (Finset.mem_filter.mp hi).2
      have ht := hDB_thin _ hmem
      obtain ⟨u, hu, hu_eq⟩ := ht.1
      have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hinv : uOf i = u := by
        dsimp only [uOf]; rw [← hu_eq]
        exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      exact ⟨ht.2, hinv ▸ huW, hinv ▸ hu_eq⟩
    have hinj_on : Set.InjOn uOf I_f := fun i hi j hj hij => by
      have h1 := (hIu i hi).2.2; have h2 := (hIu j hj).2.2
      exact hinj_x (Subtype.ext (smul_right_injective (Amb d) hR.ne' (by change R • (x i : Amb d) = R • (x j : Amb d); rw [← h1, hij, h2])))
    rw [show I_f.card = F_u.card from (Finset.card_image_of_injOn hinj_on).symm]
    have hsep_F : ∀ a ∈ F_u, ∀ b ∈ F_u, a ≠ b → r0 ≤ ‖a - b‖ := fun a ha b hb hab => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR (u := uOf i) (v := uOf j)
        (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [(hIu i hi).2.1])
        (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [(hIu j hj).2.1])).2
      rw [(hIu i hi).2.2, (hIu j hj).2.2] at hbil
      have := hsep_all i j (fun h => hab (by rw [h])); have : r0 ≤ c_sep / 2 := min_le_left _ _; linarith
    have hpk := htsp W r0 |δ| F_u hW_pos hr0_pos (by linarith) (abs_nonneg δ) hδ_half
      (fun u hu => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu; exact ⟨(hIu i hi).1, (hIu i hi).2.1⟩) hsep_F
    refine hpk.trans ?_
    have hpow_d1 : (W / r0) ^ d * (r0 / W) ≤ (1 / r0) ^ d * W ^ ((d : ℝ) - 1) := by
      rw [div_pow, div_pow, one_pow]
      have hWd1 : W ^ d * W⁻¹ = W ^ ((d : ℝ) - 1) := by
        rw [← Real.rpow_natCast W d, ← Real.rpow_neg_one, ← Real.rpow_add hW_pos, sub_eq_add_neg]
      calc W ^ d / r0 ^ d * (r0 / W) = r0 * (1 / r0 ^ d) * (W ^ d * W⁻¹) := by field_simp [hW_pos.ne', hr0_pos.ne']
        _ ≤ 1 * (1 / r0 ^ d) * (W ^ d * W⁻¹) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr0_le1 (by positivity)) (by positivity)
        _ = (1 / r0 ^ d) * W ^ ((d : ℝ) - 1) := by rw [one_mul, hWd1]
    calc C_tsp * (|δ| + r0 / W) * (W / r0) ^ d
        = C_tsp * (|δ| * (W / r0) ^ d + (W / r0) ^ d * (r0 / W)) := by ring
      _ ≤ C_tsp * (|δ| * ((1 / r0) ^ d * W ^ d) + (1 / r0) ^ d * W ^ ((d : ℝ) - 1)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hpow_d1) hC_tsp.le
          rw [div_pow, div_pow, one_pow]; ring_nf; exact le_rfl
      _ = C_tcard * (|δ| * W ^ d + W ^ ((d : ℝ) - 1)) := by dsimp only [C_tcard]; ring
  have hvol_DB : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D \ B} ≤ C_tvol * (|δ| * W ^ d) := by
    let A_ann : Set (Ed d) := {u : Ed d | (1 - |δ|) * W ≤ ‖u‖ ∧ ‖u‖ ≤ W}
    have hA_m : MeasurableSet A_ann :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    have hN_int : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D \ B} ≤
        (sphereArea d)⁻¹ * volume.real A_ann := by
      have hS_ann : MeasurableSet (Part4aEqualAreaAndDiv.eaChart d z U R '' A_ann) := by
        have hcomp : IsCompact A_ann :=
          (isCompact_closedBall (0 : Ed d) W).of_isClosed_subset
            ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
            (fun u hu => by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2)
        have hcont : ContinuousOn (Part4aEqualAreaAndDiv.eaChart d z U R) A_ann := fun u hu =>
          ((Part4aEqualAreaAndDiv.eaChart_contDiff_bounds d hd 0).choose_spec.2 hz hUz hR
            (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hu.2, hW_le_cea])).1.continuousAt.continuousWithinAt
        exact (hcomp.image_of_continuousOn hcont).isClosed.measurableSet
      have hsub2 : {y : S d | R • (y : Amb d) ∈ D \ B} ⊆
          {y : S d | R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' A_ann} := by
        intro y hy; have ht := hDB_thin _ hy; obtain ⟨u, hu, hu_eq⟩ := ht.1
        have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        have hinv := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (u := u)
          (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
        exact ⟨u, ⟨by rw [← hinv, hu_eq]; exact ht.2, huW⟩, hu_eq⟩
      have hm1 : (sigma d).real {y : S d | R • (y : Amb d) ∈ D \ B} ≤
          (sigma d).real {y : S d | R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' A_ann} :=
        measureReal_mono hsub2 (measure_ne_top (sigma d) _)
      have hvol_eq : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' A_ann} =
          (sphereArea d)⁻¹ * volume.real A_ann := by
        have hS_m : MeasurableSet {y : S d | R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' A_ann} :=
          (continuous_subtype_val.const_smul R).measurable hS_ann
        have hl : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' A_ann} =
            (N : ℝ) * ∫ y : S d, (Part4aEqualAreaAndDiv.eaChart d z U R '' A_ann).indicator (fun _ => (1 : ℝ))
              (R • (y : Amb d)) ∂(sigma d) := by
          congr 1
          rw [← mul_one ((sigma d).real _), ← smul_eq_mul, ← integral_indicator_const (1 : ℝ) hS_m]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only
          by_cases hy : R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' A_ann
          · rw [Set.indicator_of_mem (show y ∈ {y : S d | R • (y : Amb d) ∈ _} from hy), Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem (show y ∉ {y : S d | R • (y : Amb d) ∈ _} from hy), Set.indicator_of_notMem hy]
        have hsupp_ind : ∀ a : Amb d, a ∉ Part4aEqualAreaAndDiv.eaChart d z U R '' Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) →
            (Part4aEqualAreaAndDiv.eaChart d z U R '' A_ann).indicator (fun _ => (1 : ℝ)) a = 0 := fun a ha =>
          Set.indicator_of_notMem (fun h => ha <| by
            obtain ⟨u, hu, rfl⟩ := h
            exact ⟨u, by rw [Metric.mem_ball, dist_zero_right]; unfold Part4aEqualAreaAndDiv.c_ea' at hWR; linarith [hu.2, Part4aEqualAreaAndDiv.c_ea_pos d hd], rfl⟩) _
        have hea_int := eaChart_N_sigma_integral hd hN hz hUz
          (f := (Part4aEqualAreaAndDiv.eaChart d z U R '' A_ann).indicator (fun _ => (1 : ℝ))) hsupp_ind
        dsimp only at hea_int
        rw [hl, hea_int]
        congr 1
        have hA_sub : A_ann ⊆ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := fun u hu => by
          rw [Metric.mem_ball, dist_zero_right]; unfold Part4aEqualAreaAndDiv.c_ea' at hWR; linarith [hu.2, Part4aEqualAreaAndDiv.c_ea_pos d hd]
        have hind : ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
              (Part4aEqualAreaAndDiv.eaChart d z U R '' A_ann).indicator (fun _ => (1 : ℝ))
                (Part4aEqualAreaAndDiv.eaChart d z U R u) =
            ∫ u in A_ann, (1 : ℝ) := by
          rw [← integral_indicator hA_m, ← integral_indicator Metric.isOpen_ball.measurableSet]
          congr 1; ext u
          by_cases hu : u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)
          · rw [Set.indicator_of_mem hu]
            have hu_le : ‖u‖ ≤ Part4aEqualAreaAndDiv.c_ea d * R :=
              (show ‖u‖ < Part4aEqualAreaAndDiv.c_ea d * R by simpa [Metric.mem_ball, dist_zero_right] using hu).le
            by_cases huA : u ∈ A_ann
            · rw [Set.indicator_of_mem huA,
                Set.indicator_of_mem (show Part4aEqualAreaAndDiv.eaChart d z U R u ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' A_ann from ⟨u, huA, rfl⟩)]
            · rw [Set.indicator_of_notMem huA,
                Set.indicator_of_notMem (show Part4aEqualAreaAndDiv.eaChart d z U R u ∉ Part4aEqualAreaAndDiv.eaChart d z U R '' A_ann from fun ⟨v, hv, hvu⟩ => huA <| by
                  have h1 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (u := v) (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hv.2])
                  have h2 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (u := u) (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_le)
                  exact (show v = u by rw [← h1, hvu, h2]) ▸ hv)]
          · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h => hu (hA_sub h))]
        rw [hind, setIntegral_const, smul_eq_mul, mul_one]
      exact (mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg N)).trans_eq hvol_eq
    have hvol_ann : volume.real A_ann ≤ (d : ℝ) * |δ| * W ^ d * vol1 := by
      have hsub_diff : A_ann ⊆ Metric.closedBall (0 : Ed d) W \ Metric.ball (0 : Ed d) ((1 - |δ|) * W) := fun u hu =>
        ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2,
         by simp only [Metric.mem_ball, dist_zero_right, not_lt]; exact hu.1⟩
      have hcb_fin : volume (Metric.closedBall (0 : Ed d) W) < ⊤ := measure_closedBall_lt_top
      have h1 : volume.real A_ann ≤ volume.real (Metric.closedBall (0 : Ed d) W \ Metric.ball (0 : Ed d) ((1 - |δ|) * W)) :=
        measureReal_mono hsub_diff (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hcb_fin).ne
      have hsub_in : Metric.ball (0 : Ed d) ((1 - |δ|) * W) ⊆ Metric.closedBall (0 : Ed d) W :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by nlinarith [abs_nonneg δ]))
      rw [measureReal_sdiff (μ := volume) hsub_in Metric.isOpen_ball.measurableSet hcb_fin.ne] at h1
      have hv1 : volume.real (Metric.closedBall (0 : Ed d) W) = W ^ d * vol1 :=
        volume_real_closedBall_ed d 0 hW_pos.le
      have hv2 : volume.real (Metric.ball (0 : Ed d) ((1 - |δ|) * W)) = ((1 - |δ|) * W) ^ d * vol1 := by
        have hpos : 0 < (1 - |δ|) * W := mul_pos (by linarith) hW_pos
        rw [volume_real_ball_ed d 0 hpos]
        have hcb_eq : volume.real (Metric.ball (0 : Ed d) 1) = vol1 :=
          volume_real_ball_eq_closedBall_ed (by omega) 0 one_pos
        rw [hcb_eq]
      rw [hv1, hv2, mul_pow] at h1
      have hpow_diff : 1 - (1 - |δ|) ^ d ≤ (d : ℝ) * |δ| := by
        have hbern : 1 - (d : ℝ) * |δ| ≤ (1 - |δ|) ^ d := by
          have h1' := one_add_mul_le_pow (show (-2 : ℝ) ≤ -|δ| by linarith) d
          have hsub : (1 : ℝ) + -|δ| = 1 - |δ| := by ring
          rw [hsub] at h1'; linarith
        linarith
      refine h1.trans ?_
      calc W ^ d * vol1 - (1 - |δ|) ^ d * W ^ d * vol1 = (1 - (1 - |δ|) ^ d) * (W ^ d * vol1) := by ring
        _ ≤ ((d : ℝ) * |δ|) * (W ^ d * vol1) := mul_le_mul_of_nonneg_right hpow_diff (by positivity)
        _ = (d : ℝ) * |δ| * W ^ d * vol1 := by ring
    exact hN_int.trans ((mul_le_mul_of_nonneg_left hvol_ann (by have := sphereArea_pos d; positivity)).trans_eq
      (by dsimp only [C_tvol]; ring))
  by_cases hW16 : 16 ≤ W
  · set δ' : ℝ := |δ| + 4 / W
    have hδ'_half : δ' ≤ 1 / 2 := by
      dsimp only [δ']; have h4W : 4 / W ≤ 1 / 4 := by rw [div_le_iff₀ hW_pos]; linarith
      linarith [(deformDelta0_spec hd).2.1]
    let A_E2 : Set (Ed d) := {u : Ed d | (1 - δ') * W ≤ ‖u‖ ∧ ‖u‖ ≤ W}
    let E₂' : Set (Amb d) := E₂ ∩ (Part4aEqualAreaAndDiv.eaChart d z U R '' A_E2)
    have hE2'_meas : MeasurableSet E₂' := by
      have hcomp : IsCompact A_E2 :=
        (isCompact_closedBall (0 : Ed d) W).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
          (fun u hu => by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2)
      have hcont : ContinuousOn (Part4aEqualAreaAndDiv.eaChart d z U R) A_E2 := fun u hu =>
        ((Part4aEqualAreaAndDiv.eaChart_contDiff_bounds d hd 0).choose_spec.2 hz hUz hR
          (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hu.2, hW_le_cea])).1.continuousAt.continuousWithinAt
      exact hE₂_meas.inter (hcomp.image_of_continuousOn hcont).isClosed.measurableSet
    have hcongr_E2 : ptsDoubleOn d N N N x x (D \ B) E₂ K1_sh = ptsDoubleOn d N N N x x (D \ B) E₂' K1_sh := by
      refine ptsDoubleOn_congr_right_set Set.inter_subset_left fun y₁ y₂ h1 h2 h2not => ?_
      have h1t := hDB_thin _ h1
      obtain ⟨u₁, hu₁, hu₁_eq⟩ := h1t.1
      have hu₁W : ‖u₁‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₁
      have hinv₁ := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (u := u₁)
        (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      have hu₁_lo : (1 - |δ|) * W ≤ ‖u₁‖ := by rw [← hinv₁, hu₁_eq]; exact h1t.2
      obtain ⟨u₂, hu₂, hu₂_eq⟩ := hE₂_sub h2
      have hu₂W : ‖u₂‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₂
      have hu₂_lt : ‖u₂‖ < (1 - δ') * W := by
        by_contra hge; push Not at hge
        exact h2not ⟨h2, ⟨u₂, ⟨hge, hu₂W⟩, hu₂_eq⟩⟩
      have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR (u := u₁) (v := u₂)
        (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
        (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)).1
      rw [hu₁_eq, hu₂_eq] at hbil
      have htri : ‖u₁‖ ≤ ‖u₂‖ + ‖u₁ - u₂‖ := by
        have := norm_add_le u₂ (u₁ - u₂); rw [add_sub_cancel] at this; linarith
      have hδ'_eq : (1 - δ') * W = (1 - |δ|) * W - 4 := by
        dsimp only [δ']; field_simp [hW_pos.ne']; ring
      have hdist2 : 2 ≤ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ := by linarith
      exact hK1_zero _ _ hdist2
    rw [hcongr_E2]
    have hcard_E2' : ((Finset.univ.filter (fun j : Fin N => R • (x j : Amb d) ∈ E₂')).card : ℝ) ≤
        5 * C_tcard * (|δ| * W ^ d + W ^ ((d : ℝ) - 1)) := by
      let I_f := Finset.univ.filter (fun j : Fin N => R • (x j : Amb d) ∈ E₂')
      let uOf : Fin N → Ed d := fun i => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (x i : Amb d))
      let F_u : Finset (Ed d) := I_f.image uOf
      have hIu : ∀ j ∈ I_f, (1 - δ') * W ≤ ‖uOf j‖ ∧ ‖uOf j‖ ≤ W ∧
          Part4aEqualAreaAndDiv.eaChart d z U R (uOf j) = R • (x j : Amb d) := fun j hj => by
        obtain ⟨_, u, huA, hu_eq⟩ := (Finset.mem_filter.mp hj).2
        have hinv : uOf j = u := by
          dsimp only [uOf]; rw [← hu_eq]
          exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [huA.2])
        exact ⟨hinv ▸ huA.1, hinv ▸ huA.2, hinv ▸ hu_eq⟩
      have hinj_on : Set.InjOn uOf I_f := fun i hi j hj hij => by
        have h1 := (hIu i hi).2.2; have h2 := (hIu j hj).2.2
        exact hinj_x (Subtype.ext (smul_right_injective (Amb d) hR.ne' (by change R • (x i : Amb d) = R • (x j : Amb d); rw [← h1, hij, h2])))
      rw [show I_f.card = F_u.card from (Finset.card_image_of_injOn hinj_on).symm]
      have hsep_F : ∀ a ∈ F_u, ∀ b ∈ F_u, a ≠ b → r0 ≤ ‖a - b‖ := fun a ha b hb hab => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR (u := uOf i) (v := uOf j)
          (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [(hIu i hi).2.1])
          (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [(hIu j hj).2.1])).2
        rw [(hIu i hi).2.2, (hIu j hj).2.2] at hbil
        have := hsep_all i j (fun h => hab (by rw [h])); have : r0 ≤ c_sep / 2 := min_le_left _ _; linarith
      have hpk := htsp W r0 δ' F_u hW_pos hr0_pos (by linarith) (by dsimp only [δ']; positivity) hδ'_half
        (fun u hu => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu; exact ⟨(hIu i hi).1, (hIu i hi).2.1⟩) hsep_F
      have hWd1 : W ^ d * W⁻¹ = W ^ ((d : ℝ) - 1) := by
        rw [← Real.rpow_natCast W d, ← Real.rpow_neg_one, ← Real.rpow_add hW_pos, sub_eq_add_neg]
      have hsum_d : (δ' + r0 / W) * (W / r0) ^ d ≤ 5 * (1 / r0) ^ d * (|δ| * W ^ d + W ^ ((d : ℝ) - 1)) := by
        rw [div_pow, div_pow, one_pow]
        have h1 : δ' + r0 / W ≤ |δ| + 5 * W⁻¹ := by dsimp only [δ']; rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith [inv_pos.mpr hW_pos]
        calc (δ' + r0 / W) * (W ^ d / r0 ^ d)
            ≤ (|δ| + 5 * W⁻¹) * (W ^ d / r0 ^ d) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (1 / r0 ^ d) * (|δ| * W ^ d + 5 * (W ^ d * W⁻¹)) := by ring
          _ = (1 / r0 ^ d) * (|δ| * W ^ d + 5 * W ^ ((d : ℝ) - 1)) := by rw [hWd1]
          _ ≤ (1 / r0 ^ d) * (5 * |δ| * W ^ d + 5 * W ^ ((d : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg δ, pow_nonneg hW_pos.le d]) (by positivity)
          _ = 5 * (1 / r0 ^ d) * (|δ| * W ^ d + W ^ ((d : ℝ) - 1)) := by ring
      calc (F_u.card : ℝ) ≤ C_tsp * (δ' + r0 / W) * (W / r0) ^ d := hpk
        _ = C_tsp * ((δ' + r0 / W) * (W / r0) ^ d) := by ring
        _ ≤ C_tsp * (5 * (1 / r0) ^ d * (|δ| * W ^ d + W ^ ((d : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hsum_d hC_tsp.le
        _ = 5 * C_tcard * (|δ| * W ^ d + W ^ ((d : ℝ) - 1)) := by dsimp only [C_tcard]; ring
    have hs := hshort_bd (hD_meas.diff hB_meas) hE2'_meas
      (M₁ := C_tcard * (|δ| * W ^ d + W ^ ((d : ℝ) - 1)))
      (M₂ := 5 * C_tcard * (|δ| * W ^ d + W ^ ((d : ℝ) - 1)))
      (V₁ := C_tvol * (|δ| * W ^ d)) (M_sh := C_ker)
      (by positivity) (by positivity) (by have := sphereArea_pos d; positivity) (by linarith only [hC_ker]) (K_sh := K1_sh)
      (fun y₁ y₂ h1 h2 hne => hdom_sh y₁ y₂ h1.1 (hE₂_sub h2.1) hne)
      (fun i j hij _ _ => hsep_all i j hij) (fun i j hij _ _ => hsep_all i j hij)
      (fun i j hij _ _ => hsep_all i j (fun h => hij (by rw [h])))
      (by convert hcard_DB) (by convert hcard_E2') (by convert hvol_DB)
    have hV_le : C_tvol * (|δ| * W ^ d) ≤ C_tvol * (|δ| * W ^ d + W ^ ((d : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hW_pos.le ((d : ℝ) - 1)]) (by have := sphereArea_pos d; positivity)
    have hmax_le : 6 * C_tcard + C_tvol ≤ max (6 * C_tcard + C_tvol) (16 * (2 * C_card + C_vol)) := le_max_left _ _
    calc |ptsDoubleOn d N N N x x (D \ B) E₂' K1_sh|
        ≤ C_short * C_ker * (C_tcard * (|δ| * W ^ d + W ^ ((d : ℝ) - 1)) +
            5 * C_tcard * (|δ| * W ^ d + W ^ ((d : ℝ) - 1)) + C_tvol * (|δ| * W ^ d)) := hs
      _ ≤ C_short * C_ker * ((6 * C_tcard + C_tvol) * (|δ| * W ^ d + W ^ ((d : ℝ) - 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
      _ ≤ C_short * C_ker * max (6 * C_tcard + C_tvol) (16 * (2 * C_card + C_vol)) *
            (|δ| * W ^ d + energyErr d a_exp W) := by
          rw [mul_assoc (C_short * C_ker)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hmax_le (add_le_add le_rfl hWd1_le_err) (by positivity) (by have := sphereArea_pos d; positivity)) (by positivity)
  · push Not at hW16
    have hcard_DB_D : ((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D \ B)).card : ℝ) ≤ C_card * W ^ d :=
      (Nat.cast_le.mpr (Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩)).trans hcard_D
    have hcard_E2_D : ((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ E₂)).card : ℝ) ≤ C_card * W ^ d :=
      (Nat.cast_le.mpr (Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hE₂_sub (Finset.mem_filter.mp hi).2⟩)).trans hcard_D
    have hvol_DB_D : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D \ B} ≤ C_vol * W ^ d :=
      (mul_le_mul_of_nonneg_left (measureReal_mono (s₁ := {y : S d | R • (y : Amb d) ∈ D \ B})
        (s₂ := {y : S d | R • (y : Amb d) ∈ D}) (fun y hy => hy.1) (measure_ne_top (sigma d) _)) (Nat.cast_nonneg N)).trans hvol_D
    have hs := hshort_bd (hD_meas.diff hB_meas) hE₂_meas
      (M₁ := C_card * W ^ d) (M₂ := C_card * W ^ d) (V₁ := C_vol * W ^ d) (M_sh := C_ker)
      (by positivity) (by positivity) (by have := sphereArea_pos d; positivity) (by linarith only [hC_ker]) (K_sh := K1_sh)
      (fun y₁ y₂ h1 h2 hne => hdom_sh y₁ y₂ h1.1 (hE₂_sub h2) hne)
      (fun i j hij _ _ => hsep_all i j hij) (fun i j hij _ _ => hsep_all i j hij)
      (fun i j hij _ _ => hsep_all i j (fun h => hij (by rw [h])))
      (by convert hcard_DB_D) (by convert hcard_E2_D) (by convert hvol_DB_D)
    have hWd_16 : W ^ d ≤ 16 * energyErr d a_exp W := by
      have h1 : W ^ d = W * W ^ ((d : ℝ) - 1) := by
        rw [← Real.rpow_natCast W d, show W * W ^ ((d : ℝ) - 1) = W ^ (1 : ℝ) * W ^ ((d : ℝ) - 1) by rw [Real.rpow_one],
          ← Real.rpow_add hW_pos]; congr 1; ring
      rw [h1]
      calc W * W ^ ((d : ℝ) - 1) ≤ 16 * W ^ ((d : ℝ) - 1) := mul_le_mul_of_nonneg_right hW16.le (by positivity)
        _ ≤ 16 * energyErr d a_exp W := mul_le_mul_of_nonneg_left hWd1_le_err (by norm_num)
    have hmax_le : 16 * (2 * C_card + C_vol) ≤ max (6 * C_tcard + C_tvol) (16 * (2 * C_card + C_vol)) := le_max_right _ _
    calc |ptsDoubleOn d N N N x x (D \ B) E₂ K1_sh|
        ≤ C_short * C_ker * ((2 * C_card + C_vol) * W ^ d) := hs.trans_eq (by ring)
      _ ≤ C_short * C_ker * ((2 * C_card + C_vol) * (16 * energyErr d a_exp W)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWd_16 (by have := sphereArea_pos d; positivity)) (by positivity)
      _ = C_short * C_ker * ((16 * (2 * C_card + C_vol)) * energyErr d a_exp W) := by ring
      _ ≤ C_short * C_ker * max (6 * C_tcard + C_tvol) (16 * (2 * C_card + C_vol)) *
            (|δ| * W ^ d + energyErr d a_exp W) := by
          rw [mul_assoc (C_short * C_ker)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hmax_le (by linarith [mul_nonneg (abs_nonneg δ) (pow_nonneg hW_pos.le d)]) hErr_nn (by have := sphereArea_pos d; positivity)) (by positivity)

private lemma deformK1_thin_dyadic_bound {d N : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (ha_pos : 0 < 2 * p - ((d : ℝ) - s)) (m_ord : ℕ) (hN : 2 ≤ N)
    {x : Fin N → S d} {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W δ C_ball C_cut C_ker C_sh C_bp C_tsp : ℝ}
    (hW1 : 1 ≤ W) (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hδ : |δ| ≤ deformDelta0 d hd) (hC_ball : 0 < C_ball) (hC_cut : 0 < C_cut) (hC_ker : 1 ≤ C_ker)
    (hC_sh : 1 ≤ C_sh) (hC_bp : 0 < C_bp) (hC_tsp : 0 < C_tsp)
    (hDB_cc : HasClippedCount d N N x p m_ord (C_ball + C_cut)
      (eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W \ deformPiece d hd z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W δ))
    {E₂ : Set (Amb d)} {C₂ : ℝ} (hC₂_le : C₂ ≤ C_ball + C_cut)
    (hE₂_cc : HasClippedCount d N N x p m_ord C₂ E₂)
    (hker : ∀ {r : ℝ}, 1 ≤ r → r ≤ 32 * W →
      let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      let χ_B : Amb d → ℝ := fun y => stressChi (‖y - R • z‖ / (2 * W))
      let H1 : Amb d → Amb d → ℝ := fun a b => χ_B a * χ_B b * shellBump (‖a - b‖ / r) * deformK1 hd z U R s a b
      ContDiff ℝ ((2 * m_ord : ℕ) : WithTop ℕ∞) (Function.uncurry H1) ∧
      ∀ l ≤ 2 * m_ord, ∀ q : Amb d × Amb d, ‖iteratedFDeriv ℝ l (Function.uncurry H1) q‖ ≤ C_ker * r ^ (-s - (l : ℝ)))
    (hsh_bd : ∀ {C₁ C₂' : ℝ} {E₁' E₂' : Set (Amb d)},
      HasClippedCount d N N x p m_ord C₁ E₁' → HasClippedCount d N N x p m_ord C₂' E₂' →
      ∀ {r M_H N_net : ℝ}, 1 ≤ r → 8 * r ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) → 0 ≤ M_H → 0 ≤ N_net →
      ∀ {H : Amb d → Amb d → ℝ}, ContDiff ℝ ((2 * m_ord : ℕ) : WithTop ℕ∞) (Function.uncurry H) →
      (∀ a, H a a = 0) → (∀ a b, 2 * r < ‖a - b‖ → H a b = 0) →
      (∀ k ≤ 2 * m_ord, ∀ q : Amb d × Amb d, ‖iteratedFDeriv ℝ k (Function.uncurry H) q‖ ≤ M_H * r ^ (-(k : ℝ))) →
      let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      let E_act : Set (S d) := {y : S d | R • (y : Amb d) ∈ E₁' ∧ ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂' ∧ ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * r}
      (∀ A : Finset (S d), (∀ a ∈ A, a ∈ E_act) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r / R ≤ ‖(a : Amb d) - (b : Amb d)‖) → (A.card : ℝ) ≤ N_net) →
      |ptsDoubleOn d N N N x x E₁' E₂' H| ≤ C_sh * C₁ * C₂' * M_H * N_net * r ^ (2 * ((d : ℝ) - p)))
    (hbp : ∀ {r : ℝ}, 0 < r → r ≤ 4 * W → ∀ A : Finset (S d),
      (∀ a ∈ A, (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (a : Amb d) ∈ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r ≤ ‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (a : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (b : Amb d)‖) →
      (A.card : ℝ) ≤ C_bp * (W / r) ^ d)
    (htsp : ∀ (W r δ : ℝ) (F : Finset (Ed d)), 0 < W → 0 < r → r ≤ 4 * W → 0 ≤ δ → δ ≤ 1 / 2 →
      (∀ u ∈ F, (1 - δ) * W ≤ ‖u‖ ∧ ‖u‖ ≤ W) → (∀ a ∈ F, ∀ b ∈ F, a ≠ b → r ≤ ‖a - b‖) →
      (F.card : ℝ) ≤ C_tsp * (δ + r / W) * (W / r) ^ d) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let D : Set (Amb d) := eaBall d z U R W
    let B : Set (Amb d) := deformPiece d hd z U R W δ
    let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
    let C_dy : ℝ := (1 - (2 : ℝ) ^ (-a_exp))⁻¹
    let C_tpk : ℝ := max (C_tsp * (2 : ℝ) ^ d) (C_bp * (32 : ℝ) ^ (d - 1))
    let H1_k : ℕ → Amb d → Amb d → ℝ := fun k a b =>
      stressChi (‖a - R • z‖ / (2 * W)) * stressChi (‖b - R • z‖ / (2 * W)) *
        shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1)) * deformK1 hd z U R s a b
    |∑ k ∈ Finset.range (dyadicN W), ptsDoubleOn d N N N x x (D \ B) E₂ (H1_k k)| ≤
      C_sh * (C_ball + C_cut) * (C_ball + C_cut) * C_ker * C_tpk * max C_dy ((2 : ℝ) ^ (1 - a_exp)) *
        (|δ| * W ^ d + energyErr d a_exp W) := by
  intro R D B a_exp C_dy C_tpk H1_k
  have hR : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hδ_half : |δ| ≤ 1 / 2 := (hδ.trans (deformDelta0_spec hd).2.1).trans (by norm_num)
  have hDB_thin : ∀ y ∈ D \ B, y ∈ D ∧ (1 - |δ|) * W ≤ ‖Part4aEqualAreaAndDiv.eaChartInv d z U R y‖ := fun y hy =>
    eaBall_sdiff_deformPiece_thin hd hz hUz hR hW_pos.le hW_le_cea hy
  have hdy := dyadic_sum_rpow_neg (show -a_exp < 0 by linarith)
  have hC_dy : 0 < C_dy := inv_pos.mpr (by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -a_exp < 0)])
  have hErr_nn : 0 ≤ energyErr d a_exp W := by
    unfold energyErr; exact mul_nonneg (by positivity) (by linarith [dyadicJ_ge_one a_exp W])
  set K_dy : ℕ := dyadicN W
  have hshell_k : ∀ k ∈ Finset.range K_dy,
      |ptsDoubleOn d N N N x x (D \ B) E₂ (H1_k k)| ≤
        (C_sh * (C_ball + C_cut) * (C_ball + C_cut) * C_ker * C_tpk) *
          (|δ| * W ^ d * ((2 : ℝ) ^ k) ^ (-a_exp) +
           (2 : ℝ) ^ (1 - a_exp) * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp)) := fun k hk => by
    set rk : ℝ := (2 : ℝ) ^ (k + 1)
    have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
    have hrk_pos : 0 < rk := by positivity
    have hrk32 : rk ≤ 32 * W :=
      (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hk)).trans (dyadicN_le hW1)
    have h8rk : 8 * rk ≤ 3 * R := by nlinarith only [hrk32, hWR, hc'_le8, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
    have hker_k := hker hrk1 hrk32
    have hnet : ∀ A : Finset (S d),
        (∀ a ∈ A, a ∈ {y : S d | R • (y : Amb d) ∈ D \ B ∧ ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∧
          ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * rk}) →
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → rk / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
        (A.card : ℝ) ≤ C_tpk * (|δ| * (W / rk) ^ d + (W / rk) ^ (d - 1)) := fun A hA hsepA => by
      by_cases hrk2W : rk / 2 ≤ W
      · let uOf : S d → Ed d := fun a => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (a : Amb d))
        let F_u : Finset (Ed d) := A.image uOf
        have hAu : ∀ a ∈ A, (1 - |δ|) * W ≤ ‖uOf a‖ ∧ ‖uOf a‖ ≤ W ∧
            Part4aEqualAreaAndDiv.eaChart d z U R (uOf a) = R • (a : Amb d) := fun a ha => by
          have ht := hDB_thin _ (hA a ha).1; obtain ⟨u, hu, hu_eq⟩ := ht.1
          have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
          have hinv : uOf a = u := by
            dsimp only [uOf]; rw [← hu_eq]
            exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [huW, hW_le_cea])
          exact ⟨ht.2, hinv ▸ huW, hinv ▸ hu_eq⟩
        have hinj_A : Set.InjOn uOf A := fun a ha b hb hab => by
          have h1 := (hAu a ha).2.2; have h2 := (hAu b hb).2.2
          exact Subtype.ext (smul_right_injective (Amb d) hR.ne' (by change R • (a : Amb d) = R • (b : Amb d); rw [← h1, hab, h2]))
        rw [show A.card = F_u.card from (Finset.card_image_of_injOn hinj_A).symm]
        have hsep_F : ∀ u ∈ F_u, ∀ v ∈ F_u, u ≠ v → rk / 2 ≤ ‖u - v‖ := fun u hu v hv huv => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
          have hab : a ≠ b := fun h => huv (by rw [h])
          have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR (u := uOf a) (v := uOf b)
            (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [(hAu a ha).2.1, hW_le_cea])
            (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [(hAu b hb).2.1, hW_le_cea])).2
          rw [(hAu a ha).2.2, (hAu b hb).2.2] at hbil
          have hRab : rk ≤ ‖R • (a : Amb d) - R • (b : Amb d)‖ := by
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
            exact (div_le_iff₀ hR).mp (hsepA a ha b hb hab) |>.trans_eq (mul_comm _ _)
          linarith only [hbil, hRab]
        have hpk := htsp W (rk / 2) |δ| F_u hW_pos (by positivity) (by linarith only [hrk2W, hW_pos]) (abs_nonneg δ) hδ_half
          (fun u hu => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu; exact ⟨(hAu a ha).1, (hAu a ha).2.1⟩) hsep_F
        have hpow_eq : (W / (rk / 2)) ^ d = (2 : ℝ) ^ d * (W / rk) ^ d := by
          rw [show W / (rk / 2) = 2 * (W / rk) by ring, mul_pow]
        have hpow_d1 : (rk / 2 / W) * (W / rk) ^ d = (1 / 2) * (W / rk) ^ (d - 1) := by
          obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
          rw [hm, Nat.add_sub_cancel, pow_succ']; field_simp [hW_pos.ne', hrk_pos.ne']
        calc (F_u.card : ℝ) ≤ C_tsp * (|δ| + rk / 2 / W) * (W / (rk / 2)) ^ d := hpk
          _ = (C_tsp * (2 : ℝ) ^ d) * (|δ| * (W / rk) ^ d + (1 / 2) * (W / rk) ^ (d - 1)) := by
              rw [hpow_eq]; calc C_tsp * (|δ| + rk / 2 / W) * ((2 : ℝ) ^ d * (W / rk) ^ d)
                  = (C_tsp * (2 : ℝ) ^ d) * (|δ| * (W / rk) ^ d + (rk / 2 / W) * (W / rk) ^ d) := by ring
                _ = _ := by rw [hpow_d1]
          _ ≤ C_tpk * (|δ| * (W / rk) ^ d + (W / rk) ^ (d - 1)) := by
              refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (by positivity)
              linarith only [pow_nonneg (div_nonneg hW_pos.le hrk_pos.le) (d - 1)]
      · push Not at hrk2W
        have hsepR : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → W ≤ ‖R • (a : Amb d) - R • (b : Amb d)‖ := fun a ha b hb hab => by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
          have := (div_le_iff₀ hR).mp (hsepA a ha b hb hab)
          linarith only [this, hrk2W, hW_pos]
        have h1 := hbp hW_pos (by linarith only [hW_pos]) A (fun a ha => (hA a ha).1.1) hsepR
        rw [div_self hW_pos.ne', one_pow, mul_one] at h1
        have h32W : (1 : ℝ) ≤ (32 * (W / rk)) ^ (d - 1) :=
          one_le_pow₀ (by rw [← mul_div_assoc, one_le_div hrk_pos]; linarith only [hrk32])
        rw [mul_pow] at h32W
        calc (A.card : ℝ) ≤ C_bp := h1
          _ ≤ C_bp * ((32 : ℝ) ^ (d - 1) * (W / rk) ^ (d - 1)) := by
              simpa [mul_one] using mul_le_mul_of_nonneg_left h32W hC_bp.le
          _ = (C_bp * (32 : ℝ) ^ (d - 1)) * (W / rk) ^ (d - 1) := by ring
          _ ≤ C_tpk * (|δ| * (W / rk) ^ d + (W / rk) ^ (d - 1)) :=
              mul_le_mul (le_max_right _ _) (by linarith [mul_nonneg (abs_nonneg δ) (pow_nonneg (div_nonneg hW_pos.le hrk_pos.le) d)])
                (by positivity) (by positivity)
    have hb := hsh_bd hDB_cc hE₂_cc hrk1 h8rk
      (M_H := C_ker * rk ^ (-s)) (N_net := C_tpk * (|δ| * (W / rk) ^ d + (W / rk) ^ (d - 1)))
      (by positivity) (by positivity)
      hker_k.1 (fun a => by dsimp only [H1_k]; rw [sub_self, norm_zero, zero_div, shellBump_zero_of_abs_le_half (by norm_num), mul_zero, zero_mul])
      (fun a b hab => by dsimp only [H1_k]; rw [shellBump_zero_of_two_le_abs (by rw [abs_of_nonneg (by positivity), le_div_iff₀ hrk_pos]; linarith), mul_zero, zero_mul])
      (fun l hl q => by
        have hpow : rk ^ (-s - (l : ℝ)) = rk ^ (-s) * rk ^ (-(l : ℝ)) := by rw [sub_eq_add_neg, Real.rpow_add hrk_pos]
        rw [mul_assoc, ← hpow]; exact hker_k.2 l hl q) hnet
    have hC2_mono : C_sh * (C_ball + C_cut) * C₂ ≤ C_sh * (C_ball + C_cut) * (C_ball + C_cut) :=
      mul_le_mul_of_nonneg_left hC₂_le (by positivity)
    have hexp1 : rk ^ (-s) * (W / rk) ^ d * rk ^ (2 * ((d : ℝ) - p)) = W ^ d * rk ^ (-a_exp) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast rk d, ← Real.rpow_neg hrk_pos.le]
      calc rk ^ (-s) * (W ^ d * rk ^ (-(d : ℝ))) * rk ^ (2 * ((d : ℝ) - p))
          = W ^ d * (rk ^ (-s) * rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p))) := by ring
        _ = W ^ d * rk ^ (-s + -(d : ℝ) + 2 * ((d : ℝ) - p)) := by rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]
        _ = W ^ d * rk ^ (-a_exp) := by congr 2; dsimp only [a_exp]; ring
    have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hexp2 : rk ^ (-s) * (W / rk) ^ (d - 1) * rk ^ (2 * ((d : ℝ) - p)) = W ^ ((d : ℝ) - 1) * rk ^ (1 - a_exp) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast W (d - 1), ← Real.rpow_natCast rk (d - 1),
        ← Real.rpow_neg hrk_pos.le, hd1_cast]
      calc rk ^ (-s) * (W ^ ((d : ℝ) - 1) * rk ^ (-((d : ℝ) - 1))) * rk ^ (2 * ((d : ℝ) - p))
          = W ^ ((d : ℝ) - 1) * (rk ^ (-s) * rk ^ (-((d : ℝ) - 1)) * rk ^ (2 * ((d : ℝ) - p))) := by ring
        _ = W ^ ((d : ℝ) - 1) * rk ^ (-s + -((d : ℝ) - 1) + 2 * ((d : ℝ) - p)) := by rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]
        _ = W ^ ((d : ℝ) - 1) * rk ^ (1 - a_exp) := by congr 2; dsimp only [a_exp]; ring
    have hrk_a : rk ^ (-a_exp) ≤ ((2 : ℝ) ^ k) ^ (-a_exp) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by linarith)
    have hrk_1a : rk ^ (1 - a_exp) = (2 : ℝ) ^ (1 - a_exp) * ((2 : ℝ) ^ k) ^ (1 - a_exp) := by
      dsimp only [rk]; rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
    have hinner : rk ^ (-s) * (|δ| * (W / rk) ^ d + (W / rk) ^ (d - 1)) * rk ^ (2 * ((d : ℝ) - p)) ≤
        |δ| * W ^ d * ((2 : ℝ) ^ k) ^ (-a_exp) + (2 : ℝ) ^ (1 - a_exp) * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp) := by
      have hsp : rk ^ (-s) * (|δ| * (W / rk) ^ d + (W / rk) ^ (d - 1)) * rk ^ (2 * ((d : ℝ) - p)) =
          |δ| * (rk ^ (-s) * (W / rk) ^ d * rk ^ (2 * ((d : ℝ) - p))) +
          (rk ^ (-s) * (W / rk) ^ (d - 1) * rk ^ (2 * ((d : ℝ) - p))) := by ring
      rw [hsp, hexp1, hexp2, hrk_1a]
      have h1 := mul_le_mul_of_nonneg_left hrk_a (show 0 ≤ |δ| * W ^ d by positivity)
      linarith
    calc |ptsDoubleOn d N N N x x (D \ B) E₂ (H1_k k)|
        ≤ (C_sh * (C_ball + C_cut) * C₂) * C_ker * C_tpk *
            (rk ^ (-s) * (|δ| * (W / rk) ^ d + (W / rk) ^ (d - 1)) * rk ^ (2 * ((d : ℝ) - p))) := by
          refine hb.trans_eq ?_; ring
      _ ≤ (C_sh * (C_ball + C_cut) * (C_ball + C_cut) * C_ker * C_tpk) *
            (|δ| * W ^ d * ((2 : ℝ) ^ k) ^ (-a_exp) +
             (2 : ℝ) ^ (1 - a_exp) * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2_mono (by positivity)) (by positivity))
            hinner (by positivity) (by positivity)
  have hsum_1 : ∑ k ∈ Finset.range K_dy, |δ| * W ^ d * ((2 : ℝ) ^ k) ^ (-a_exp) ≤ C_dy * (|δ| * W ^ d) := by
    rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (hdy K_dy) (by positivity)).trans_eq (mul_comm _ _)
  have hsum_2 : ∑ k ∈ Finset.range K_dy, (2 : ℝ) ^ (1 - a_exp) * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp) ≤
      (2 : ℝ) ^ (1 - a_exp) * energyErr d a_exp W := by
    rw [← Finset.mul_sum]; unfold energyErr dyadicJ
    have h1 : ∑ k ∈ Finset.range K_dy, ((2 : ℝ) ^ k) ^ (1 - a_exp) ≤
        1 + ∑ k ∈ Finset.range K_dy, ((2 : ℝ) ^ k) ^ (1 - a_exp) := by linarith
    calc (2 : ℝ) ^ (1 - a_exp) * W ^ ((d : ℝ) - 1) * ∑ k ∈ Finset.range K_dy, ((2 : ℝ) ^ k) ^ (1 - a_exp)
        ≤ (2 : ℝ) ^ (1 - a_exp) * W ^ ((d : ℝ) - 1) * (1 + ∑ k ∈ Finset.range K_dy, ((2 : ℝ) ^ k) ^ (1 - a_exp)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 : ℝ) ^ (1 - a_exp) * (W ^ ((d : ℝ) - 1) * (1 + ∑ k ∈ Finset.range K_dy, ((2 : ℝ) ^ k) ^ (1 - a_exp))) := by ring
  calc |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x (D \ B) E₂ (H1_k k)|
      ≤ ∑ k ∈ Finset.range K_dy, |ptsDoubleOn d N N N x x (D \ B) E₂ (H1_k k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (C_sh * (C_ball + C_cut) * (C_ball + C_cut) * C_ker * C_tpk) *
          ((∑ k ∈ Finset.range K_dy, |δ| * W ^ d * ((2 : ℝ) ^ k) ^ (-a_exp)) +
           (∑ k ∈ Finset.range K_dy, (2 : ℝ) ^ (1 - a_exp) * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum hshell_k
    _ ≤ (C_sh * (C_ball + C_cut) * (C_ball + C_cut) * C_ker * C_tpk) *
          (C_dy * (|δ| * W ^ d) + (2 : ℝ) ^ (1 - a_exp) * energyErr d a_exp W) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum_1 hsum_2) (by positivity)
    _ ≤ (C_sh * (C_ball + C_cut) * (C_ball + C_cut) * C_ker * C_tpk) *
          (max C_dy ((2 : ℝ) ^ (1 - a_exp)) * (|δ| * W ^ d + energyErr d a_exp W)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := mul_le_mul_of_nonneg_right (le_max_left C_dy ((2 : ℝ) ^ (1 - a_exp))) (show 0 ≤ |δ| * W ^ d by positivity)
        have h2 := mul_le_mul_of_nonneg_right (le_max_right C_dy ((2 : ℝ) ^ (1 - a_exp))) hErr_nn
        linarith
    _ = _ := by ring

/-- Full-ball bound and thin-shell difference bound for the rank-2 first-variation kernel `deformK1`. -/
theorem deform_first_var_ball_and_sdiff_bound {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hp_hi : p < 1) (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_fv : ℝ, 0 < C_fv ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W δ : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (_ : |δ| ≤ deformDelta0 d hd),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let D : Set (Amb d) := eaBall d z U R W
        let B : Set (Amb d) := deformPiece d hd z U R W δ
        let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
        |ptsDoubleOn d N N N x x D D (deformK1 hd z U R s)| ≤ C_fv * W ^ d ∧
        |ptsDoubleOn d N N N x x D D (deformK1 hd z U R s) -
          ptsDoubleOn d N N N x x B B (deformK1 hd z U R s)| ≤
          C_fv * (|δ| * W ^ d + energyErr d a_exp W) := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα_pos : 0 < (d : ℝ) - s := by linarith
  have hp_pos : 0 < p := by linarith
  set a_exp : ℝ := 2 * p - ((d : ℝ) - s)
  have ha_pos : 0 < a_exp := by linarith
  obtain ⟨C_ball, hC_ball, hball_cc⟩ := clipped_count_eaBall hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_cut, hC_cut, hcut⟩ := clipped_count_ellipsoidCut hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc 1
  obtain ⟨C_ker, hC_ker, hker⟩ := deform_kernels_shell_bounds hd hs_pos (2 * m_ord)
  obtain ⟨C_short, hC_short, hshort_bd⟩ := ptsDoubleOn_short_dominated_bound hd hs_pos hsd hc_sep
  obtain ⟨C_sh, hC_sh, hsh_bd⟩ := ptsDoubleOn_biv_shell_bound hd m_ord
  obtain ⟨C_bp, hC_bp, hbp⟩ := eaBall_packing_le hd
  obtain ⟨C_tsp, hC_tsp, htsp⟩ := thin_shell_packing_le hd
  set C_dy : ℝ := (1 - (2 : ℝ) ^ (-a_exp))⁻¹
  have hC_dy : 0 < C_dy := inv_pos.mpr (by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -a_exp < 0)])
  have hdy := dyadic_sum_rpow_neg (show -a_exp < 0 by linarith)
  set r0 : ℝ := min (c_sep / 2) 1
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  set vol1 : ℝ := volume.real (Metric.closedBall (0 : Ed d) 1)
  have hvol1 : 0 < vol1 := volume_real_unit_closedBall_ed_pos d
  set C_vol : ℝ := (sphereArea d)⁻¹ * vol1
  set C_tvol : ℝ := (sphereArea d)⁻¹ * (d : ℝ) * vol1
  set C_card : ℝ := C_bp * (1 / r0) ^ d
  set C_tcard : ℝ := C_tsp * (1 / r0) ^ d
  set C_tpk : ℝ := max (C_tsp * (2 : ℝ) ^ d) (C_bp * (32 : ℝ) ^ (d - 1))
  set C_full : ℝ := C_short * C_ker * (2 * C_card + C_vol) +
    C_sh * C_ball * C_ball * C_ker * (C_bp * (32 : ℝ) ^ d) * C_dy
  set C_thin_sh : ℝ := C_short * C_ker * max (6 * C_tcard + C_tvol) (16 * (2 * C_card + C_vol))
  set C_thin_dy : ℝ := C_sh * (C_ball + C_cut) * (C_ball + C_cut) * C_ker * C_tpk * max C_dy ((2 : ℝ) ^ (1 - a_exp))
  set C_thin_one : ℝ := C_thin_sh + C_thin_dy
  set C_fv : ℝ := max C_full (3 * C_thin_one)
  refine ⟨C_fv, by have := sphereArea_pos d; positivity,
    fun {N x} hcfg {z} hz {U} hUz {W δ} hW1 hWR hδ => ?_⟩
  intro R D B a_exp'
  have hR : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hD_cc : HasClippedCount d N N x p m_ord C_ball D := hball_cc hcfg hz hUz hW1 hWR
  have hB_cc : HasClippedCount d N N x p m_ord C_cut B :=
    hcut hcfg hz hUz hW1 hWR (fun _ => diagExpEquiv d hd δ)
      (fun _ => diagExpEquiv_det hd δ)
      (fun _ u => diagExpEquiv_bilip hd (hδ.trans (deformDelta0_spec hd).2.1) u)
  have hB_sub : B ⊆ D := deformPiece_subset_eaBall hd z U R W δ
  have hDB_cc : HasClippedCount d N N x p m_ord (C_ball + C_cut) (D \ B) :=
    hasClippedCount_sdiff hD_cc hB_cc hB_sub
  have hD_meas : MeasurableSet D := hD_cc.1
  have hB_meas : MeasurableSet B := hB_cc.1
  let K_1 : Amb d → Amb d → ℝ := deformK1 hd z U R s
  let K_1_D : Amb d → Amb d → ℝ := fun a b => if a ∈ D ∧ b ∈ D then K_1 a b else 0
  set K_dy : ℕ := dyadicN W
  let K1_sh : Amb d → Amb d → ℝ := fun a b => stressChi ‖a - b‖ * K_1_D a b
  let H1_k : ℕ → Amb d → Amb d → ℝ := fun k a b =>
    stressChi (‖a - R • z‖ / (2 * W)) * stressChi (‖b - R • z‖ / (2 * W)) *
      shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1)) * K_1 a b
  have hsplit_all := deformK1_split_and_bounds hd hsd hcfg.hN (x := x) hz hUz hW1 hWR hD_meas hC_ker m_ord
    fun {r} hr1 hr32 => by
      have hk := hker hz hUz hR hW1 hWR hδ hr1 hr32
      exact ⟨hk.2.1, fun a b ha hb hne => (hk.2.2.1 a b ha hb hne).2⟩
  obtain ⟨hK1D_meas, hK1_dom, hK1_split⟩ := hsplit_all
  have hsep_all : ∀ i j : Fin N, i ≠ j → c_sep ≤ ‖R • (x i : Amb d) - R • (x j : Amb d)‖ := fun i j hij =>
    sep_rescaled hcfg hij
  have hinj_x : Function.Injective x := fun i j hij => by
    by_contra hne; have hs := hsep_all i j hne; rw [hij, sub_self, norm_zero] at hs; linarith only [hs, hc_sep]
  have hdom_sh : ∀ y₁ y₂ : S d, R • (y₁ : Amb d) ∈ D → R • (y₂ : Amb d) ∈ D → y₁ ≠ y₂ →
      |K1_sh (R • (y₁ : Amb d)) (R • (y₂ : Amb d))| ≤ C_ker * shortRieszK s (R • (y₁ : Amb d) - R • (y₂ : Amb d)) := fun y₁ y₂ _ _ _ => by
    dsimp only [K1_sh, shortRieszK]; rw [abs_mul, abs_of_nonneg (stressChi_nonneg _)]
    calc stressChi _ * |K_1_D _ _| ≤ stressChi _ * (C_ker * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s)) :=
          mul_le_mul_of_nonneg_left (hK1_dom _ _) (stressChi_nonneg _)
      _ = C_ker * (stressChi _ * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s)) := by ring
  have hcard_D : ((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D)).card : ℝ) ≤ C_card * W ^ d := by
    let I_f := Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D)
    let A_S : Finset (S d) := I_f.image x
    rw [show I_f.card = A_S.card from (Finset.card_image_of_injective I_f hinj_x).symm]
    have hpk := hbp hz hUz hR hW_pos hW_le_cea hr0_pos (by linarith only [hW1, hr0_le1]) A_S
      (fun a ha => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; exact (Finset.mem_filter.mp hi).2)
      (fun a ha b hb hab => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        have hsep := hsep_all i j (fun h => hab (by rw [h]))
        exact (by linarith only [min_le_left (c_sep / 2) 1, hc_sep] : r0 ≤ c_sep).trans hsep)
    refine hpk.trans_eq ?_; dsimp only [C_card]; rw [div_eq_mul_inv, mul_pow, one_div]; ring
  have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR, hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
  have hvol_D : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D} ≤ C_vol * W ^ d := by
    dsimp only [C_vol, vol1]
    exact le_of_eq (eaBall_N_sigma_real hd hcfg.hN hz hUz hW_pos.le hW_lt_cea)
  -- Part 1: Full-ball bound `|ptsDoubleOn x x D D K_1| ≤ C_full * W ^ d`
  have hfull_bd : |ptsDoubleOn d N N N x x D D K_1| ≤ C_full * W ^ d := by
    rw [hK1_split hD_meas hD_meas subset_rfl subset_rfl]
    have hsh_v : |ptsDoubleOn d N N N x x D D K1_sh| ≤ C_short * C_ker * (2 * C_card + C_vol) * W ^ d := by
      have hs := hshort_bd hcfg.hN hD_meas hD_meas (M₁ := C_card * W ^ d) (M₂ := C_card * W ^ d) (V₁ := C_vol * W ^ d) (M_sh := C_ker)
        (by positivity) (by positivity) (by have := sphereArea_pos d; positivity) (by linarith only [hC_ker]) (K_sh := K1_sh)
        hdom_sh (fun i j hij _ _ => hsep_all i j hij) (fun i j hij _ _ => hsep_all i j hij)
        (fun i j hij _ _ => hsep_all i j (fun h => hij (by rw [h]))) hcard_D hcard_D hvol_D
      refine hs.trans_eq ?_; ring
    have hdy_k : ∀ k ∈ Finset.range K_dy,
        |ptsDoubleOn d N N N x x D D (H1_k k)| ≤
          (C_sh * C_ball * C_ball * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) * ((2 : ℝ) ^ k) ^ (-a_exp) := fun k hk => by
      set rk : ℝ := (2 : ℝ) ^ (k + 1)
      have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
      have hrk_pos : 0 < rk := by positivity
      have hrk32 : rk ≤ 32 * W :=
        (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hk)).trans (dyadicN_le hW1)
      have h8rk : 8 * rk ≤ 3 * R := by nlinarith only [hrk32, hWR, hc'_le8, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
      have hker_k := hker hz hUz hR hW1 hWR hδ hrk1 hrk32
      have hnet : ∀ A : Finset (S d),
          (∀ a ∈ A, a ∈ {y : S d | R • (y : Amb d) ∈ D ∧ ∃ y₂ : S d, R • (y₂ : Amb d) ∈ D ∧
            ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * rk}) →
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b → rk / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
          (A.card : ℝ) ≤ (C_bp * (32 : ℝ) ^ d) * (W / rk) ^ d := fun A hA hsepA => by
        have hsepR : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → rk ≤ ‖R • (a : Amb d) - R • (b : Amb d)‖ := fun a ha b hb hab => by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
          have := (div_le_iff₀ hR).mp (hsepA a ha b hb hab)
          linarith only [this]
        by_cases hrkW : rk ≤ 4 * W
        · have h1 := hbp hz hUz hR hW_pos hW_le_cea hrk_pos hrkW A (fun a ha => (hA a ha).1) hsepR
          have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ d := one_le_pow₀ (by norm_num)
          exact h1.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC_bp.le h32) (by positivity))
        · push Not at hrkW
          have h1 := hbp hz hUz hR hW_pos hW_le_cea hW_pos (by linarith only [hW_pos]) A (fun a ha => (hA a ha).1)
            (fun a ha b hb hab => (by linarith only [hrkW, hW_pos] : W ≤ rk).trans (hsepR a ha b hb hab))
          rw [div_self hW_pos.ne', one_pow, mul_one] at h1
          have h32W : (1 : ℝ) ≤ (32 * (W / rk)) ^ d := one_le_pow₀ (by rw [← mul_div_assoc, one_le_div hrk_pos]; linarith only [hrk32])
          rw [mul_pow] at h32W
          exact (h1.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left h32W hC_bp.le)).trans_eq (by ring)
      have hb := hsh_bd hcfg.hN hp_pos.le hD_cc hD_cc hrk1 h8rk
        (M_H := C_ker * rk ^ (-s)) (N_net := (C_bp * (32 : ℝ) ^ d) * (W / rk) ^ d)
        (by positivity) (by positivity)
        hker_k.2.1 (fun a => by dsimp only [H1_k]; rw [sub_self, norm_zero, zero_div, shellBump_zero_of_abs_le_half (by norm_num), mul_zero, zero_mul])
        (fun a b hab => by dsimp only [H1_k]; rw [shellBump_zero_of_two_le_abs (by rw [abs_of_nonneg (by positivity), le_div_iff₀ hrk_pos]; linarith), mul_zero, zero_mul])
        (fun l hl q => by
          have hpow : rk ^ (-s - (l : ℝ)) = rk ^ (-s) * rk ^ (-(l : ℝ)) := by rw [sub_eq_add_neg, Real.rpow_add hrk_pos]
          rw [mul_assoc, ← hpow]; exact (hker_k.2.2.2 l hl q).2) hnet
      have hrk_a : rk ^ (-a_exp) ≤ ((2 : ℝ) ^ k) ^ (-a_exp) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by linarith)
      have hexp : rk ^ (-s) * (W / rk) ^ d * rk ^ (2 * ((d : ℝ) - p)) = W ^ d * rk ^ (-a_exp) := by
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast rk d, ← Real.rpow_neg hrk_pos.le]
        calc rk ^ (-s) * (W ^ d * rk ^ (-(d : ℝ))) * rk ^ (2 * ((d : ℝ) - p))
            = W ^ d * (rk ^ (-s) * rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p))) := by ring
          _ = W ^ d * rk ^ (-s + -(d : ℝ) + 2 * ((d : ℝ) - p)) := by rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]
          _ = W ^ d * rk ^ (-a_exp) := by congr 2; dsimp only [a_exp]; ring
      calc |ptsDoubleOn d N N N x x D D (H1_k k)|
          ≤ C_sh * C_ball * C_ball * (C_ker * rk ^ (-s)) * ((C_bp * (32 : ℝ) ^ d) * (W / rk) ^ d) *
              rk ^ (2 * ((d : ℝ) - p)) := hb
        _ = (C_sh * C_ball * C_ball * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) * rk ^ (-a_exp) := by
            have := congrArg (C_sh * C_ball * C_ball * C_ker * (C_bp * (32 : ℝ) ^ d) * ·) hexp
            linarith [show C_sh * C_ball * C_ball * (C_ker * rk ^ (-s)) * ((C_bp * (32 : ℝ) ^ d) * (W / rk) ^ d) *
                rk ^ (2 * ((d : ℝ) - p)) = C_sh * C_ball * C_ball * C_ker * (C_bp * (32 : ℝ) ^ d) *
                (rk ^ (-s) * (W / rk) ^ d * rk ^ (2 * ((d : ℝ) - p))) by ring,
              show C_sh * C_ball * C_ball * C_ker * (C_bp * (32 : ℝ) ^ d) * (W ^ d * rk ^ (-a_exp)) =
                (C_sh * C_ball * C_ball * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) * rk ^ (-a_exp) by ring]
        _ ≤ (C_sh * C_ball * C_ball * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) * ((2 : ℝ) ^ k) ^ (-a_exp) :=
            mul_le_mul_of_nonneg_left hrk_a (by positivity)
    have hsum_v : |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x D D (H1_k k)| ≤
        C_sh * C_ball * C_ball * C_ker * (C_bp * (32 : ℝ) ^ d) * C_dy * W ^ d := by
      calc |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x D D (H1_k k)|
          ≤ ∑ k ∈ Finset.range K_dy, |ptsDoubleOn d N N N x x D D (H1_k k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (C_sh * C_ball * C_ball * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) *
              ∑ k ∈ Finset.range K_dy, ((2 : ℝ) ^ k) ^ (-a_exp) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hdy_k
        _ ≤ (C_sh * C_ball * C_ball * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) * C_dy :=
            mul_le_mul_of_nonneg_left (hdy K_dy) (by positivity)
        _ = _ := by ring
    exact (abs_add_le _ _).trans ((add_le_add hsh_v hsum_v).trans_eq (by dsimp only [C_full]; ring))
  -- Part 2: Thin-shell bound for `ptsDoubleOn (D \ B) E₂ K_1` where `E₂ ⊆ D` and `C₂ ≤ C_ball + C_cut`
  have hthin_bd : ∀ {E₂ : Set (Amb d)} {C₂ : ℝ}, E₂ ⊆ D → C₂ ≤ C_ball + C_cut →
      HasClippedCount d N N x p m_ord C₂ E₂ →
      |ptsDoubleOn d N N N x x (D \ B) E₂ K_1| ≤ C_thin_one * (|δ| * W ^ d + energyErr d a_exp W) := by
    intro E₂ C₂ hE₂_sub hC₂_le hE₂_cc
    rw [hK1_split (hD_meas.diff hB_meas) hE₂_cc.1 Set.sdiff_subset hE₂_sub]
    have hshort_thin := deformK1_thin_short_bound hd hc_sep hcfg.hN hsep_all hz hUz hW1 hWR hδ hD_meas hB_meas
      hC_ker hC_short hC_bp hC_tsp (s := s) (a_exp := a_exp)
      (fun hE₁ hE₂ => hshort_bd hcfg.hN hE₁ hE₂) htsp hE₂_cc.1 hE₂_sub hcard_D hvol_D
      (fun a b hab => by dsimp only [K1_sh]; rw [stressChi_zero_of_two_le hab, zero_mul]) hdom_sh
    have hdy_thin := deformK1_thin_dyadic_bound hd ha_pos m_ord hcfg.hN hz hUz hW1 hWR hδ
      hC_ball hC_cut hC_ker hC_sh hC_bp hC_tsp hDB_cc hC₂_le hE₂_cc
      (fun {r} hr1 hr32 => by
        have hk := hker hz hUz hR hW1 hWR hδ hr1 hr32
        exact ⟨hk.2.1, fun l hl q => (hk.2.2.2 l hl q).2⟩)
      (fun h1 h2 => hsh_bd hcfg.hN hp_pos.le h1 h2)
      (fun hr_pos hr4W => hbp hz hUz hR hW_pos hW_le_cea hr_pos hr4W) htsp
    exact (abs_add_le _ _).trans ((add_le_add hshort_thin hdy_thin).trans_eq (by dsimp only [C_thin_one, C_thin_sh, C_thin_dy]; ring))
  -- Combine Part 1 and Part 2 via `D = B ∪ (D \ B)`
  have hD_eq : D = B ∪ (D \ B) := (Set.union_sdiff_cancel hB_sub).symm
  have hK1_D_eq : ∀ {E₁ E₂ : Set (Amb d)}, MeasurableSet E₁ → MeasurableSet E₂ → E₁ ⊆ D → E₂ ⊆ D →
      ptsDoubleOn d N N N x x E₁ E₂ K_1 = ptsDoubleOn d N N N x x E₁ E₂ K_1_D := fun _ _ h1 h2 =>
    ptsDoubleOn_congr (fun y₁ y₂ hy₁ hy₂ _ => by
      dsimp only [K_1_D]; split_ifs with hcond
      · rfl
      · exact absurd ⟨h1 hy₁, h2 hy₂⟩ hcond) hd
  have hK1D_symm : ∀ a b, K_1_D b a = K_1_D a b := fun a b => by
    dsimp only [K_1_D]; by_cases h : a ∈ D ∧ b ∈ D
    · simp [h, K_1, deformK1_symm]
    · have h' : ¬(b ∈ D ∧ a ∈ D) := fun ⟨hb, ha⟩ => h ⟨ha, hb⟩
      simp [h, h']
  have hsplit_DB : ptsDoubleOn d N N N x x D D K_1 - ptsDoubleOn d N N N x x B B K_1 =
      ptsDoubleOn d N N N x x (D \ B) (D \ B) K_1 + 2 * ptsDoubleOn d N N N x x (D \ B) B K_1 := by
    rw [hK1_D_eq hD_meas hD_meas subset_rfl subset_rfl, hK1_D_eq hB_meas hB_meas hB_sub hB_sub,
      hK1_D_eq (hD_meas.diff hB_meas) (hD_meas.diff hB_meas) Set.sdiff_subset Set.sdiff_subset,
      hK1_D_eq (hD_meas.diff hB_meas) hB_meas Set.sdiff_subset hB_sub]
    have hK1D_int : ∀ {E₁ E₂ : Set (Amb d)}, MeasurableSet E₁ → MeasurableSet E₂ →
        E₁ ⊆ B ∪ (D \ B) → E₂ ⊆ B ∪ (D \ B) →
        (∀ a : S d, Integrable (fun b : S d => E₂.indicator (K_1_D (R • (a : Amb d))) (R • (b : Amb d))) (sigma d)) ∧
        (∀ b : S d, Integrable (fun a : S d => E₁.indicator (fun y => K_1_D y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) ∧
        Integrable (fun p : S d × S d =>
          E₁.indicator (fun a => E₂.indicator (K_1_D a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) :=
      fun hE₁ hE₂ _ _ => integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hE₁ hE₂ (M := C_ker) hK1D_meas (by linarith only [hC_ker]) hK1_dom
    have hu := ptsDoubleOn_disjoint_union_symm (pts := x) hB_meas (hD_meas.diff hB_meas)
      disjoint_sdiff_self_right hK1D_symm hK1D_int
    have hsw := ptsDoubleOn_swap_sets_of_symm (pts := x) hK1D_symm
      (hK1D_int hB_meas (hD_meas.diff hB_meas) Set.subset_union_left Set.subset_union_right).2.2
    rw [← hD_eq] at hu; linarith
  refine ⟨hfull_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), ?_⟩
  rw [hsplit_DB]
  have h1 := hthin_bd (E₂ := D \ B) (C₂ := C_ball + C_cut) Set.sdiff_subset le_rfl hDB_cc
  have h2 := hthin_bd (E₂ := B) (C₂ := C_cut) hB_sub (by linarith) hB_cc
  have hErr_nn : 0 ≤ energyErr d a_exp W := by unfold energyErr; have := dyadicJ_ge_one a_exp W; positivity
  calc |ptsDoubleOn d N N N x x (D \ B) (D \ B) K_1 + 2 * ptsDoubleOn d N N N x x (D \ B) B K_1|
      ≤ |ptsDoubleOn d N N N x x (D \ B) (D \ B) K_1| + |2 * ptsDoubleOn d N N N x x (D \ B) B K_1| :=
        abs_add_le _ _
    _ = |ptsDoubleOn d N N N x x (D \ B) (D \ B) K_1| + 2 * |ptsDoubleOn d N N N x x (D \ B) B K_1| := by
        rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    _ ≤ (3 * C_thin_one) * (|δ| * W ^ d + energyErr d a_exp W) := by linarith
    _ ≤ C_fv * (|δ| * W ^ d + energyErr d a_exp W) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ## Section 3: Collar-Trimming Energy Cost -/

/-- Energy cost of deleting a collar subset `S_drop` from an injective `c_sep`-separated configuration
inside `E ⊆ eaBall d z U R W` with `HasClippedCount`. -/
theorem trim_collar_energy_cost {d : ℕ} (hd : 2 ≤ d) {s p c_sep K_col : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hp_hi : p < 1) (hc_sep : 0 < c_sep) (hK_col : 0 ≤ K_col) (m_ord K : ℕ) :
    ∃ C_trim : ℝ, 0 < C_trim ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {C₁ : ℝ} {E : Set (Amb d)}
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (A : Fin K → (Ed d ≃L[ℝ] Ed d))
        (_ : ∀ k : Fin K, |LinearMap.det (A k).toLinearMap| = 1)
        (_ : ∀ k : Fin K, ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A k u‖ ∧ ‖A k u‖ ≤ 2 * ‖u‖)
        (S_drop : Finset (Fin n₁)),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
        E ⊆ eaBall d z U R W →
        HasClippedCount d N n₁ pts₁ p m_ord C₁ E →
        (∀ i : Fin n₁, R • (pts₁ i : Amb d) ∈ E) →
        (∀ i j : Fin n₁, i ≠ j → c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖) →
        (∀ i ∈ S_drop, ‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts₁ i : Amb d))‖ ≤ W ∧
          ∃ q : Fin (K + 1),
            |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts₁ i : Amb d)))‖ ^ 2 - W ^ 2| ≤
              K_col * W) →
        (∃ e : {i : Fin n₁ // i ∉ S_drop} ≃ Fin n₂, ∀ i, pts₂ (e i) = pts₁ i.1) →
        |localEnergy d N n₂ pts₂ E s - localEnergy d N n₁ pts₁ E s| ≤
          C_trim * (C₁ + 1) * energyErr d a_exp W := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨C_drop, hC_drop, hdrop_cc⟩ := hasClippedCount_trim_collar hd hp_hi hc_sep hK_col m_ord K
  obtain ⟨C_pot, hC_pot, hpot_bd⟩ := ptsEvalOn_riesz_near_bound hd hs_gt hsd hp_lo hc_sep m_ord
  obtain ⟨C_log, hC_log, hlog_bd⟩ := rpow_d_sub_one_mul_logFactor_le_energyErr hs_gt hsd hp_lo
  obtain ⟨C_ell, hC_ell, hell⟩ := ellipsoid_shell_packing_le hd
  set r0 : ℝ := min (c_sep / 2) 1
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  set C_ball_drop : ℝ := ((K + 1 : ℕ) : ℝ) * C_ell * (1 + K_col / r0) * (1 / r0) ^ (d - 1)
  have hCbd_nn : 0 ≤ C_ball_drop := by positivity
  set C_dy_s : ℝ := (1 - (2 : ℝ) ^ (((d : ℝ) - 1) - s))⁻¹
  have hCdy_s : 0 < C_dy_s := inv_pos.mpr (by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : ((d : ℝ) - 1) - s < 0)])
  have hdy_s := dyadic_sum_rpow_neg (show ((d : ℝ) - 1) - s < 0 by linarith)
  set C_self : ℝ := C_ball_drop * ((4 : ℝ) ^ (d - 1) * c_sep ^ (-s) + (4 : ℝ) ^ (d - 1) * C_dy_s)
  set C_trim : ℝ := 2 * C_drop * C_pot * C_log + C_drop * C_self
  refine ⟨C_trim, by positivity,
    fun {N n₁ n₂} hN {pts₁ pts₂ C₁ E} {z} hz {U} hUz {W} hW1 hWR A hAdet hAbil S_drop => ?_⟩
  intro R a_exp hE_sub hE₁ hmem₁ hsep₁ hS_col ⟨e_bij, he_eq⟩
  have hR : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have h64W : 64 * W ≤ 3 * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hE_dist : ∀ y ∈ E, ‖y - R • z‖ ≤ 2 * W := fun y hy => eaBall_dist_le hd hz hUz hR hW_le_cea (hE_sub hy)
  have hC1_nn : 0 ≤ C₁ := hE₁.2.1
  have hinj₁ : Function.Injective pts₁ := fun i j hij => by
    by_contra hne
    have hsep := hsep₁ i j hne; rw [hij, sub_self, norm_zero] at hsep; linarith
  have hmem₂ : ∀ k : Fin n₂, R • (pts₂ k : Amb d) ∈ E := fun k => by
    have hk := he_eq (e_bij.symm k); rw [Equiv.apply_symm_apply] at hk; rw [hk]; exact hmem₁ _
  have hinj₂ : Function.Injective pts₂ := fun k₁ k₂ hk => by
    have h1 := he_eq (e_bij.symm k₁); have h2 := he_eq (e_bij.symm k₂)
    rw [Equiv.apply_symm_apply] at h1 h2; rw [h1, h2] at hk
    exact e_bij.symm.injective (Subtype.ext (hinj₁ hk))
  have hS_card : (S_drop.card : ℝ) ≤ C_drop * W ^ ((d : ℝ) - 1) :=
    (hdrop_cc hN hz hUz hW1 hWR A hAdet hAbil S_drop hE_sub hE₁ hmem₁ hsep₁ hS_col ⟨e_bij, he_eq⟩).1
  -- Exact algebraic identity for `localEnergy pts₂ E s - localEnergy pts₁ E s`
  have halg : localEnergy d N n₂ pts₂ E s - localEnergy d N n₁ pts₁ E s =
      -2 * (∑ i ∈ S_drop, ptsEvalOn d N n₁ pts₁ E (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s))) +
        ∑ i ∈ S_drop, ∑ j ∈ S_drop, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0 := by
    let Q : S d → ℝ := fun a => ∫ y : S d, E.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d)
    have hQ_rev : ∀ a : S d, (∫ y : S d, E.indicator (fun b => ‖b - R • (a : Amb d)‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d)) = Q a := fun a =>
      integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only; by_cases hy : R • (y : Amb d) ∈ E
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, norm_sub_rev]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy])
    have hLE_simp : ∀ {n : ℕ} (pts : Fin n → S d), Function.Injective pts → (∀ i, R • (pts i : Amb d) ∈ E) →
        localEnergy d N n pts E s =
          (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0) -
          2 * (N : ℝ) * (∑ i : Fin n, Q (pts i)) +
          (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
            E.indicator (fun a => E.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) :=
      fun pts hinj hmem => by
        unfold localEnergy ptsDoubleOn; dsimp only
        have hs1 : (∑ i, ∑ j, if pts i ≠ pts j ∧ R • (pts i : Amb d) ∈ E ∧ R • (pts j : Amb d) ∈ E
              then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0) =
            ∑ i, ∑ j, if i ≠ j then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            simp only [hmem i, hmem j, and_true, hinj.ne_iff]
        have hs2 : (∑ i, E.indicator (fun a => ∫ y : S d, E.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d))
              (R • (pts i : Amb d))) = ∑ i, Q (pts i) :=
          Finset.sum_congr rfl fun i _ => Set.indicator_of_mem (hmem i) _
        have hs3 : (∑ j, E.indicator (fun b => ∫ y : S d, E.indicator (fun a => ‖a - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d))
              (R • (pts j : Amb d))) = ∑ j, Q (pts j) :=
          Finset.sum_congr rfl fun j _ => by rw [Set.indicator_of_mem (hmem j), hQ_rev (pts j)]
        rw [hs1, hs2, hs3]; ring
    rw [hLE_simp pts₂ hinj₂ hmem₂, hLE_simp pts₁ hinj₁ hmem₁]
    set S_keep : Finset (Fin n₁) := S_dropᶜ
    have hsumQ_2 : (∑ k : Fin n₂, Q (pts₂ k)) = ∑ i ∈ S_keep, Q (pts₁ i) := by
      trans ∑ i : {i : Fin n₁ // i ∉ S_drop}, Q (pts₁ i.1)
      · exact (Fintype.sum_equiv e_bij _ _ fun i => by rw [he_eq i]).symm
      · rw [show S_keep = Finset.univ.filter (fun i : Fin n₁ => i ∉ S_drop) by ext i; simp [S_keep]]
        exact (Finset.sum_subtype (p := fun i : Fin n₁ => i ∉ S_drop)
          (Finset.univ.filter (fun i : Fin n₁ => i ∉ S_drop)) (fun i => by simp) (fun i => Q (pts₁ i))).symm
    have hsumQ_split : (∑ i : Fin n₁, Q (pts₁ i)) = (∑ i ∈ S_keep, Q (pts₁ i)) + ∑ i ∈ S_drop, Q (pts₁ i) := by
      rw [add_comm]; exact (Finset.sum_add_sum_compl S_drop _).symm
    have hsumP_2 : (∑ k₁ : Fin n₂, ∑ k₂ : Fin n₂, if k₁ ≠ k₂ then ‖R • (pts₂ k₁ : Amb d) - R • (pts₂ k₂ : Amb d)‖ ^ (-s) else 0) =
        ∑ i ∈ S_keep, ∑ j ∈ S_keep, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0 := by
      trans ∑ i : {i : Fin n₁ // i ∉ S_drop}, ∑ j : {j : Fin n₁ // j ∉ S_drop},
          if i.1 ≠ j.1 then ‖R • (pts₁ i.1 : Amb d) - R • (pts₁ j.1 : Amb d)‖ ^ (-s) else 0
      · refine (Fintype.sum_equiv e_bij _ _ fun i => ?_).symm
        exact Fintype.sum_equiv e_bij _ _ fun j => by
          simp only [he_eq i, he_eq j, e_bij.injective.ne_iff, Subtype.coe_ne_coe]
      · have hfilt : S_keep = Finset.univ.filter (fun i : Fin n₁ => i ∉ S_drop) := by ext i; simp [S_keep]
        rw [hfilt]
        have hinner_sub : ∀ i : {i : Fin n₁ // i ∉ S_drop},
            (∑ j : {j : Fin n₁ // j ∉ S_drop}, if i.1 ≠ j.1 then ‖R • (pts₁ i.1 : Amb d) - R • (pts₁ j.1 : Amb d)‖ ^ (-s) else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n₁ => j ∉ S_drop),
              if i.1 ≠ j then ‖R • (pts₁ i.1 : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0 := fun i =>
          (Finset.sum_subtype (p := fun j : Fin n₁ => j ∉ S_drop)
            (Finset.univ.filter (fun j : Fin n₁ => j ∉ S_drop)) (fun _ => by simp)
            (fun j => if i.1 ≠ j then ‖R • (pts₁ i.1 : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0)).symm
        simp_rw [hinner_sub]
        exact (Finset.sum_subtype (p := fun i : Fin n₁ => i ∉ S_drop)
          (Finset.univ.filter (fun i : Fin n₁ => i ∉ S_drop)) (fun _ => by simp)
          (fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin n₁ => j ∉ S_drop),
            if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0)).symm
    have hsumP_split : (∑ i : Fin n₁, ∑ j : Fin n₁, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) =
        (∑ i ∈ S_keep, ∑ j ∈ S_keep, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) +
        2 * (∑ i ∈ S_drop, ∑ j : Fin n₁, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) -
        ∑ i ∈ S_drop, ∑ j ∈ S_drop, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0 := by
      have h1 : (∑ i : Fin n₁, ∑ j : Fin n₁, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) =
          (∑ i ∈ S_drop, ∑ j : Fin n₁, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) +
          (∑ i ∈ S_keep, ∑ j : Fin n₁, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) :=
        (Finset.sum_add_sum_compl S_drop _).symm
      have h2 : (∑ i ∈ S_keep, ∑ j : Fin n₁, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) =
          (∑ i ∈ S_keep, ∑ j ∈ S_drop, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) +
          (∑ i ∈ S_keep, ∑ j ∈ S_keep, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl S_drop _).symm
      have h3 : (∑ i ∈ S_keep, ∑ j ∈ S_drop, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) =
          (∑ i ∈ S_drop, ∑ j : Fin n₁, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) -
          (∑ i ∈ S_drop, ∑ j ∈ S_drop, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) := by
        have h3a : (∑ i ∈ S_keep, ∑ j ∈ S_drop, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) =
            ∑ i ∈ S_drop, ∑ j ∈ S_keep, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Ne.symm hij, norm_sub_rev]
        have h3b : (∑ i ∈ S_drop, ∑ j : Fin n₁, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) =
            (∑ i ∈ S_drop, ∑ j ∈ S_drop, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) +
            (∑ i ∈ S_drop, ∑ j ∈ S_keep, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl S_drop _).symm
        linarith
      linarith
    have hev_eq : ∀ i ∈ S_drop,
        ptsEvalOn d N n₁ pts₁ E (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s)) =
        (∑ j : Fin n₁, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) -
          (N : ℝ) * Q (pts₁ i) := fun i _ => by
      unfold ptsEvalOn; dsimp only [Q]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hmem₁ j)]
      by_cases hij : i = j
      · subst hij; simp [Real.zero_rpow (neg_ne_zero.mpr hs_pos.ne')]
      · simp [hij]
    have hsum_ev : (∑ i ∈ S_drop, ptsEvalOn d N n₁ pts₁ E (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s))) =
        (∑ i ∈ S_drop, ∑ j : Fin n₁, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) -
        (N : ℝ) * (∑ i ∈ S_drop, Q (pts₁ i)) := by
      rw [Finset.sum_congr rfl hev_eq, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsumQ_2, hsumQ_split, hsumP_2, hsumP_split, hsum_ev]; ring
  -- Bound Term 1 (`-2 * ∑_{i ∈ S_drop} ptsEvalOn`)
  have ht1 : |-2 * ∑ i ∈ S_drop, ptsEvalOn d N n₁ pts₁ E (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s))| ≤
      (2 * C_drop * C_pot * C_log) * (C₁ + 1) * energyErr d a_exp W := by
    have hpt : ∀ i ∈ S_drop, |ptsEvalOn d N n₁ pts₁ E (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s))| ≤
        C_pot * (C₁ + 1) * logFactor p ((d : ℝ) - s) W := fun i _ => by
      have hcg : ptsEvalOn d N n₁ pts₁ E (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s)) =
          ptsEvalOn d N n₁ pts₁ E (fun b => stressChi (‖R • (pts₁ i : Amb d) - b‖ / (2 : ℝ) ^ (dyadicN W)) *
            ‖R • (pts₁ i : Amb d) - b‖ ^ (-s)) := by
        refine ptsEvalOn_congr fun y hy => ?_
        have h4W : ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ≤ 4 * W := by
          have htri := norm_add_le (R • (pts₁ i : Amb d) - R • z) (R • z - R • (y : Amb d))
          rw [norm_sub_rev (R • z)] at htri; simp only [sub_add_sub_cancel] at htri
          linarith [hE_dist _ (hmem₁ i), hE_dist _ hy]
        rw [stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (h4W.trans (dyadicN_ge hW1))), one_mul]
      rw [hcg]
      exact hpot_bd hN hE₁ hW1 h64W (pts₁ i) (fun j₁ j₂ hne _ _ => hsep₁ j₁ j₂ hne)
        (fun j hne _ => hsep₁ i j (fun h => hne (by rw [h])))
    have hlog_nn : 0 ≤ logFactor p ((d : ℝ) - s) W := by
      unfold logFactor; split_ifs
      · linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * W by linarith)]
      · norm_num
    rw [abs_mul, abs_neg, abs_of_pos two_pos]
    calc 2 * |∑ i ∈ S_drop, ptsEvalOn d N n₁ pts₁ E (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s))|
        ≤ 2 * ∑ i ∈ S_drop, |ptsEvalOn d N n₁ pts₁ E (fun b => ‖R • (pts₁ i : Amb d) - b‖ ^ (-s))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
      _ ≤ 2 * ((S_drop.card : ℝ) * (C_pot * (C₁ + 1) * logFactor p ((d : ℝ) - s) W)) := by
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hpt).trans_eq ?_) zero_le_two
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((C_drop * W ^ ((d : ℝ) - 1)) * (C_pot * (C₁ + 1) * logFactor p ((d : ℝ) - s) W)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_card (by positivity)) zero_le_two
      _ = (2 * C_drop * C_pot) * (C₁ + 1) * (W ^ ((d : ℝ) - 1) * logFactor p ((d : ℝ) - s) W) := by ring
      _ ≤ (2 * C_drop * C_pot) * (C₁ + 1) * (C_log * energyErr d a_exp W) :=
          mul_le_mul_of_nonneg_left (hlog_bd hW1) (by positivity)
      _ = (2 * C_drop * C_pot * C_log) * (C₁ + 1) * energyErr d a_exp W := by ring
  -- Bound Term 2 (`∑_{i ∈ S_drop} ∑_{j ∈ S_drop, j ≠ i} ‖R•pts₁ i - R•pts₁ j‖^(-s)`)
  have ht2 : |∑ i ∈ S_drop, ∑ j ∈ S_drop, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0| ≤
      (C_drop * C_self) * (C₁ + 1) * energyErr d a_exp W := by
    have hnn_sum : 0 ≤ ∑ i ∈ S_drop, ∑ j ∈ S_drop, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    rw [abs_of_nonneg hnn_sum]
    let uOf : Fin n₁ → Ed d := fun i => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts₁ i : Amb d))
    have hI_u : ∀ i : Fin n₁, uOf i ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) ∧
        Part4aEqualAreaAndDiv.eaChart d z U R (uOf i) = R • (pts₁ i : Amb d) ∧ ‖uOf i‖ ≤ W := fun i => by
      obtain ⟨u, hu, hu_eq⟩ := hE_sub (hmem₁ i)
      have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hcb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
        simp only [Metric.mem_closedBall, dist_zero_right]; linarith
      have hinv : uOf i = u := by
        dsimp only [uOf]; rw [← hu_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR hcb
      exact ⟨hinv ▸ hcb, hinv ▸ hu_eq, hinv ▸ huW⟩
    have hinj_u : Function.Injective uOf := fun i j hij => by
      have h1 := (hI_u i).2.1; have h2 := (hI_u j).2.1
      exact hinj₁ (Subtype.ext (smul_right_injective (Amb d) hR.ne' (by change R • (pts₁ i : Amb d) = R • (pts₁ j : Amb d); rw [← h1, hij, h2])))
    have husep : ∀ i j : Fin n₁, i ≠ j → r0 ≤ ‖uOf i - uOf j‖ := fun i j hij => by
      have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR (hI_u i).1 (hI_u j).1).2
      rw [(hI_u i).2.1, (hI_u j).2.1] at hbil
      have : r0 ≤ c_sep / 2 := min_le_left _ _; linarith [hsep₁ i j hij]
    have hAext_det := extEllipsoids_det_one hAdet
    have hAext_bil := extEllipsoids_bilip hAbil
    have hcard_ball : ∀ (S_sub : Finset (Fin n₁)) (u0 : Ed d) (t_ed : ℝ),
        S_sub ⊆ S_drop → 1 ≤ t_ed → (∀ j ∈ S_sub, ‖uOf j - u0‖ ≤ t_ed) →
        (S_sub.card : ℝ) ≤ C_ball_drop * t_ed ^ (d - 1) := fun S_sub u0 t_ed hsub ht1 hrad => by
      have hcov : S_sub ⊆ Finset.univ.biUnion (fun q : Fin (K + 1) =>
          S_sub.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)) := fun i hi => by
        obtain ⟨q, hq⟩ := (hS_col i (hsub hi)).2
        exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨hi, hq⟩⟩
      have hle : (S_sub.card : ℝ) ≤ ∑ q : Fin (K + 1),
          ((S_sub.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      refine hle.trans ?_
      have hq_bd : ∀ q : Fin (K + 1),
          ((S_sub.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)).card : ℝ) ≤
            C_ell * (1 + K_col / r0) * (t_ed / r0) ^ (d - 1) := fun q => by
        set Iq := S_sub.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)
        set Fq : Finset (Ed d) := Iq.image uOf
        rw [show Iq.card = Fq.card from (Finset.card_image_of_injOn hinj_u.injOn).symm]
        refine hell (extEllipsoids A q) (hAext_det q) (hAext_bil q) u0 W t_ed r0 (K_col / r0) Fq
          hW_pos (by linarith) hr0_pos (by linarith) (by positivity) ?_ ?_
        · intro u hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
          have hi' := Finset.mem_filter.mp hi
          have hcan : (K_col / r0) * W * r0 = K_col * W := by field_simp [hr0_pos.ne']
          exact ⟨hrad i hi'.1, by rw [hcan]; exact hi'.2⟩
        · intro u hu v hv huv
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          exact husep i j (fun h => huv (congr_arg uOf h))
      calc ∑ q : Fin (K + 1), ((S_sub.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)).card : ℝ)
          ≤ ∑ _q : Fin (K + 1), (C_ell * (1 + K_col / r0) * (t_ed / r0) ^ (d - 1)) := Finset.sum_le_sum fun q _ => hq_bd q
        _ = ((K + 1 : ℕ) : ℝ) * C_ell * (1 + K_col / r0) * ((1 / r0) * t_ed) ^ (d - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ = C_ball_drop * t_ed ^ (d - 1) := by rw [mul_pow]; dsimp only [C_ball_drop]; ring
    have hinner_i : ∀ i ∈ S_drop,
        (∑ j ∈ S_drop, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) ≤ C_self := fun i hi => by
      set K_dy : ℕ := dyadicN W
      set S_near : Finset (Fin n₁) := S_drop.filter (fun j => i ≠ j ∧ ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ≤ 2)
      let S_sh : ℕ → Finset (Fin n₁) := fun k =>
        S_drop.filter (fun j => i ≠ j ∧ (2 : ℝ) ^ k < ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ∧
          ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ≤ (2 : ℝ) ^ (k + 1))
      have hcov : S_drop.filter (fun j => i ≠ j) ⊆ S_near ∪ (Finset.range K_dy).biUnion S_sh := fun j hj => by
        obtain ⟨hjS, hij⟩ := Finset.mem_filter.mp hj
        by_cases h2 : ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ≤ 2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjS, hij, h2⟩)
        · push Not at h2
          apply Finset.mem_union_right
          have h4W : ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ≤ (2 : ℝ) ^ K_dy := by
            have htri := norm_add_le (R • (pts₁ i : Amb d) - R • z) (R • z - R • (pts₁ j : Amb d))
            rw [norm_sub_rev (R • z)] at htri; simp only [sub_add_sub_cancel] at htri
            exact (by linarith [hE_dist _ (hmem₁ i), hE_dist _ (hmem₁ j)] : _ ≤ 4 * W).trans (dyadicN_ge hW1)
          -- Pick largest `k < K_dy` with `2^k < d_ij`
          have hex : ∃ k < K_dy, (2 : ℝ) ^ k < ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ∧
              ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ≤ (2 : ℝ) ^ (k + 1) := by
            let P : ℕ → Prop := fun m => ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ≤ (2 : ℝ) ^ m
            have hexP : ∃ m, P m := ⟨K_dy, h4W⟩
            let m0 := Nat.find hexP
            have hm0_le : m0 ≤ K_dy := Nat.find_min' hexP h4W
            have hm0_pos : 1 ≤ m0 := by
              by_contra h0; push Not at h0
              have hm00 : m0 = 0 := Nat.lt_one_iff.mp h0
              have hP0 : P 0 := hm00 ▸ Nat.find_spec hexP
              simp only [P, pow_zero] at hP0; linarith
            refine ⟨m0 - 1, by omega, ?_, ?_⟩
            · have hlt := Nat.find_min hexP (show m0 - 1 < m0 by omega)
              dsimp only [P] at hlt; linarith
            · rw [Nat.sub_add_cancel hm0_pos]; exact Nat.find_spec hexP
          obtain ⟨k, hk, hlo, hhi⟩ := hex
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, Finset.mem_filter.mpr ⟨hjS, hij, hlo, hhi⟩⟩
      have hsum_le : (∑ j ∈ S_drop, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0) ≤
          (∑ j ∈ S_near, ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s)) +
          ∑ k ∈ Finset.range K_dy, ∑ j ∈ S_sh k, ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity).trans ?_
        have hun := Finset.sum_union_inter (s₁ := S_near) (s₂ := (Finset.range K_dy).biUnion S_sh)
          (f := fun j => ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s))
        have hnn_inter : 0 ≤ ∑ j ∈ S_near ∩ (Finset.range K_dy).biUnion S_sh,
            ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) := Finset.sum_nonneg fun _ _ => by positivity
        have hun_le : (∑ j ∈ S_near ∪ (Finset.range K_dy).biUnion S_sh,
            ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s)) ≤
            (∑ j ∈ S_near, ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s)) +
            ∑ j ∈ (Finset.range K_dy).biUnion S_sh, ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) := by linarith
        have hdisj_sh : Set.PairwiseDisjoint (↑(Finset.range K_dy) : Set ℕ) S_sh := by
          intro k₁ _ k₂ _ hne
          change Disjoint (S_sh k₁) (S_sh k₂)
          rw [Finset.disjoint_left]; intro j hj₁ hj₂
          have h1 := (Finset.mem_filter.mp hj₁).2.2
          have h2 := (Finset.mem_filter.mp hj₂).2.2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hlt
            linarith
          · have : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) hgt
            linarith
        exact hun_le.trans (add_le_add le_rfl (le_of_eq (Finset.sum_biUnion hdisj_sh)))
      have hnear_bd : (∑ j ∈ S_near, ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s)) ≤
          C_ball_drop * (4 : ℝ) ^ (d - 1) * c_sep ^ (-s) := by
        have hpt : ∀ j ∈ S_near, ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) ≤ c_sep ^ (-s) := fun j hj =>
          Real.rpow_le_rpow_of_nonpos hc_sep (hsep₁ i j (Finset.mem_filter.mp hj).2.1) (by linarith)
        have hrad : ∀ j ∈ S_near, ‖uOf j - uOf i‖ ≤ 4 := fun j hj => by
          have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR (hI_u j).1 (hI_u i).1).1
          rw [(hI_u j).2.1, (hI_u i).2.1, norm_sub_rev (R • (pts₁ j : Amb d))] at hbil
          linarith [(Finset.mem_filter.mp hj).2.2]
        have hcb := hcard_ball S_near (uOf i) 4 (Finset.filter_subset _ _) (by norm_num) hrad
        calc ∑ j ∈ S_near, ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s)
            ≤ (S_near.card : ℝ) * c_sep ^ (-s) := by
              refine (Finset.sum_le_sum hpt).trans_eq ?_; simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (C_ball_drop * (4 : ℝ) ^ (d - 1)) * c_sep ^ (-s) := mul_le_mul_of_nonneg_right hcb (by positivity)
      have hsh_bd_k : ∀ k ∈ Finset.range K_dy,
          (∑ j ∈ S_sh k, ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s)) ≤
            (C_ball_drop * (4 : ℝ) ^ (d - 1)) * ((2 : ℝ) ^ k) ^ (((d : ℝ) - 1) - s) := fun k _ => by
        have hpt : ∀ j ∈ S_sh k, ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) ≤ ((2 : ℝ) ^ k) ^ (-s) := fun j hj =>
          Real.rpow_le_rpow_of_nonpos (by positivity) (Finset.mem_filter.mp hj).2.2.1.le (by linarith)
        have hrad : ∀ j ∈ S_sh k, ‖uOf j - uOf i‖ ≤ 4 * (2 : ℝ) ^ k := fun j hj => by
          have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR (hI_u j).1 (hI_u i).1).1
          rw [(hI_u j).2.1, (hI_u i).2.1, norm_sub_rev (R • (pts₁ j : Amb d))] at hbil
          have hhi := (Finset.mem_filter.mp hj).2.2.2; rw [pow_succ'] at hhi; linarith
        have hcb := hcard_ball (S_sh k) (uOf i) (4 * (2 : ℝ) ^ k) (Finset.filter_subset _ _)
          (by have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith) hrad
        have hd1_c : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hpow_c : ((2 : ℝ) ^ k) ^ (d - 1) * ((2 : ℝ) ^ k) ^ (-s) = ((2 : ℝ) ^ k) ^ (((d : ℝ) - 1) - s) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ k) (d - 1), ← Real.rpow_add (by positivity), hd1_c, ← sub_eq_add_neg]
        calc ∑ j ∈ S_sh k, ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s)
            ≤ ((S_sh k).card : ℝ) * ((2 : ℝ) ^ k) ^ (-s) := by
              refine (Finset.sum_le_sum hpt).trans_eq ?_; simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (C_ball_drop * (4 * (2 : ℝ) ^ k) ^ (d - 1)) * ((2 : ℝ) ^ k) ^ (-s) := mul_le_mul_of_nonneg_right hcb (by positivity)
          _ = (C_ball_drop * (4 : ℝ) ^ (d - 1)) * (((2 : ℝ) ^ k) ^ (d - 1) * ((2 : ℝ) ^ k) ^ (-s)) := by rw [mul_pow]; ring
          _ = (C_ball_drop * (4 : ℝ) ^ (d - 1)) * ((2 : ℝ) ^ k) ^ (((d : ℝ) - 1) - s) := by rw [hpow_c]
      have hsh_tot : ∑ k ∈ Finset.range K_dy, ∑ j ∈ S_sh k, ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) ≤
          C_ball_drop * (4 : ℝ) ^ (d - 1) * C_dy_s := by
        calc _ ≤ (C_ball_drop * (4 : ℝ) ^ (d - 1)) * ∑ k ∈ Finset.range K_dy, ((2 : ℝ) ^ k) ^ (((d : ℝ) - 1) - s) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hsh_bd_k
          _ ≤ (C_ball_drop * (4 : ℝ) ^ (d - 1)) * C_dy_s := mul_le_mul_of_nonneg_left (hdy_s K_dy) (by positivity)
      exact hsum_le.trans ((add_le_add hnear_bd hsh_tot).trans_eq (by dsimp only [C_self]; ring))
    have hWd1_err : W ^ ((d : ℝ) - 1) ≤ energyErr d a_exp W := by
      unfold energyErr; exact le_mul_of_one_le_right (by positivity) (dyadicJ_ge_one a_exp W)
    calc (∑ i ∈ S_drop, ∑ j ∈ S_drop, if i ≠ j then ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ ^ (-s) else 0)
        ≤ (S_drop.card : ℝ) * C_self := by
          refine (Finset.sum_le_sum hinner_i).trans_eq ?_; simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_drop * W ^ ((d : ℝ) - 1)) * C_self := mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ = (C_drop * C_self) * W ^ ((d : ℝ) - 1) := by ring
      _ ≤ (C_drop * C_self) * energyErr d a_exp W := mul_le_mul_of_nonneg_left hWd1_err (by positivity)
      _ = (C_drop * C_self) * 1 * energyErr d a_exp W := by ring
      _ ≤ (C_drop * C_self) * (C₁ + 1) * energyErr d a_exp W :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (le_trans (by positivity) hWd1_err)
  rw [halg]
  exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp only [C_trim]; ring))

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless
