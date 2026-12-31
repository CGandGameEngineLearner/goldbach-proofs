import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cDeformFirstVar

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy hiding Amb Ed S

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

/-! ## Section 1: Disjoint Two-Piece Merging Helpers -/

private lemma merge_two_piece_pts {d N m₁ m₂ : ℕ} {pts₁ : Fin m₁ → S d} {pts₂ : Fin m₂ → S d}
    {E₁ E₂ : Set (Amb d)} (hdisj : Disjoint E₁ E₂)
    (hinj₁ : Function.Injective pts₁) (hinj₂ : Function.Injective pts₂)
    (hmem₁ : ∀ i : Fin m₁, ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₁ i : Amb d) ∈ E₁)
    (hmem₂ : ∀ j : Fin m₂, ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ j : Amb d) ∈ E₂) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let pts : Fin (m₁ + m₂) → S d := fun k => Sum.elim pts₁ pts₂ (finSumFinEquiv.symm k)
    Function.Injective pts ∧
    (∀ k : Fin (m₁ + m₂), R • (pts k : Amb d) ∈ E₁ ∪ E₂) ∧
    (∀ f : Amb d → ℝ,
      Integrable (fun y : S d => E₁.indicator f (R • (y : Amb d))) (sigma d) →
      Integrable (fun y : S d => E₂.indicator f (R • (y : Amb d))) (sigma d) →
      ptsEvalOn d N (m₁ + m₂) pts (E₁ ∪ E₂) f =
        ptsEvalOn d N m₁ pts₁ E₁ f + ptsEvalOn d N m₂ pts₂ E₂ f) ∧
    (∀ K : Amb d → Amb d → ℝ, (∀ a b, K b a = K a b) →
      (∀ a : S d, Integrable (fun b : S d => E₁.indicator (K (R • (a : Amb d))) (R • (b : Amb d))) (sigma d)) →
      (∀ a : S d, Integrable (fun b : S d => E₂.indicator (K (R • (a : Amb d))) (R • (b : Amb d))) (sigma d)) →
      (∀ b : S d, Integrable (fun a : S d => E₁.indicator (fun y => K y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) →
      (∀ b : S d, Integrable (fun a : S d => E₂.indicator (fun y => K y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) →
      Integrable (fun p : S d × S d =>
        E₁.indicator (fun a => E₁.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) →
      Integrable (fun p : S d × S d =>
        E₁.indicator (fun a => E₂.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) →
      Integrable (fun p : S d × S d =>
        E₂.indicator (fun a => E₁.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) →
      Integrable (fun p : S d × S d =>
        E₂.indicator (fun a => E₂.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) →
      ptsDoubleOn d N (m₁ + m₂) (m₁ + m₂) pts pts (E₁ ∪ E₂) (E₁ ∪ E₂) K =
        ptsDoubleOn d N m₁ m₁ pts₁ pts₁ E₁ E₁ K +
        ptsDoubleOn d N m₂ m₂ pts₂ pts₂ E₂ E₂ K +
        2 * ptsDoubleOn d N m₁ m₂ pts₁ pts₂ E₁ E₂ K) := by
  intro R pts
  have hnot12 : ∀ a : Amb d, a ∈ E₁ → a ∉ E₂ := fun a ha h2 => Set.disjoint_left.mp hdisj ha h2
  have hnot21 : ∀ a : Amb d, a ∈ E₂ → a ∉ E₁ := fun a ha h1 => Set.disjoint_right.mp hdisj ha h1
  have hinj : Function.Injective pts := fun k₁ k₂ hk => by
    dsimp only [pts] at hk
    cases h₁ : finSumFinEquiv.symm k₁ with
    | inl i₁ =>
      cases h₂ : finSumFinEquiv.symm k₂ with
      | inl i₂ =>
        rw [h₁, h₂, Sum.elim_inl, Sum.elim_inl] at hk
        exact finSumFinEquiv.symm.injective (by rw [h₁, h₂, hinj₁ hk])
      | inr j₂ =>
        rw [h₁, h₂, Sum.elim_inl, Sum.elim_inr] at hk
        have h1 := hmem₁ i₁; rw [hk] at h1
        exact absurd (hmem₂ j₂) (hnot12 _ h1)
    | inr j₁ =>
      cases h₂ : finSumFinEquiv.symm k₂ with
      | inl i₂ =>
        rw [h₁, h₂, Sum.elim_inr, Sum.elim_inl] at hk
        have h2 := hmem₂ j₁; rw [hk] at h2
        exact absurd (hmem₁ i₂) (hnot21 _ h2)
      | inr j₂ =>
        rw [h₁, h₂, Sum.elim_inr, Sum.elim_inr] at hk
        exact finSumFinEquiv.symm.injective (by rw [h₁, h₂, hinj₂ hk])
  have hmem : ∀ k : Fin (m₁ + m₂), R • (pts k : Amb d) ∈ E₁ ∪ E₂ := fun k => by
    dsimp only [pts]
    cases h : finSumFinEquiv.symm k with
    | inl i => rw [Sum.elim_inl]; exact Or.inl (hmem₁ i)
    | inr j => rw [Sum.elim_inr]; exact Or.inr (hmem₂ j)
  have hsum_split : ∀ g : S d → ℝ,
      (∑ k : Fin (m₁ + m₂), g (pts k)) = (∑ i : Fin m₁, g (pts₁ i)) + ∑ j : Fin m₂, g (pts₂ j) := fun g => by
    trans ∑ u : Fin m₁ ⊕ Fin m₂, g (Sum.elim pts₁ pts₂ u)
    · exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun k => rfl
    · exact Fintype.sum_sum_type _
  have heval : ∀ f : Amb d → ℝ,
      Integrable (fun y : S d => E₁.indicator f (R • (y : Amb d))) (sigma d) →
      Integrable (fun y : S d => E₂.indicator f (R • (y : Amb d))) (sigma d) →
      ptsEvalOn d N (m₁ + m₂) pts (E₁ ∪ E₂) f =
        ptsEvalOn d N m₁ pts₁ E₁ f + ptsEvalOn d N m₂ pts₂ E₂ f := fun f hf1 hf2 => by
    unfold ptsEvalOn; dsimp only
    have hs1 : (∑ k : Fin (m₁ + m₂), (E₁ ∪ E₂).indicator f (R • (pts k : Amb d))) =
        (∑ i : Fin m₁, E₁.indicator f (R • (pts₁ i : Amb d))) +
        ∑ j : Fin m₂, E₂.indicator f (R • (pts₂ j : Amb d)) := by
      have h1 : (∑ k : Fin (m₁ + m₂), (E₁ ∪ E₂).indicator f (R • (pts k : Amb d))) =
          ∑ k : Fin (m₁ + m₂), f (R • (pts k : Amb d)) :=
        Finset.sum_congr rfl fun k _ => Set.indicator_of_mem (hmem k) _
      rw [h1, hsum_split (fun a => f (R • (a : Amb d)))]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => (Set.indicator_of_mem (hmem₁ i) _).symm
      · exact Finset.sum_congr rfl fun j _ => (Set.indicator_of_mem (hmem₂ j) _).symm
    have hind : (fun y : S d => (E₁ ∪ E₂).indicator f (R • (y : Amb d))) =
        fun y : S d => E₁.indicator f (R • (y : Amb d)) + E₂.indicator f (R • (y : Amb d)) :=
      funext fun y => congr_fun (Set.indicator_union_of_disjoint hdisj f) (R • (y : Amb d))
    rw [hs1, hind, integral_add hf1 hf2]; ring
  have hdbl : ∀ K : Amb d → Amb d → ℝ, (∀ a b, K b a = K a b) →
      (∀ a : S d, Integrable (fun b : S d => E₁.indicator (K (R • (a : Amb d))) (R • (b : Amb d))) (sigma d)) →
      (∀ a : S d, Integrable (fun b : S d => E₂.indicator (K (R • (a : Amb d))) (R • (b : Amb d))) (sigma d)) →
      (∀ b : S d, Integrable (fun a : S d => E₁.indicator (fun y => K y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) →
      (∀ b : S d, Integrable (fun a : S d => E₂.indicator (fun y => K y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) →
      Integrable (fun p : S d × S d =>
        E₁.indicator (fun a => E₁.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) →
      Integrable (fun p : S d × S d =>
        E₁.indicator (fun a => E₂.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) →
      Integrable (fun p : S d × S d =>
        E₂.indicator (fun a => E₁.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) →
      Integrable (fun p : S d × S d =>
        E₂.indicator (fun a => E₂.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) →
      ptsDoubleOn d N (m₁ + m₂) (m₁ + m₂) pts pts (E₁ ∪ E₂) (E₁ ∪ E₂) K =
        ptsDoubleOn d N m₁ m₁ pts₁ pts₁ E₁ E₁ K +
        ptsDoubleOn d N m₂ m₂ pts₂ pts₂ E₂ E₂ K +
        2 * ptsDoubleOn d N m₁ m₂ pts₁ pts₂ E₁ E₂ K :=
    fun K hK_symm hi1 hi2 hi1' hi2' hp11 hp12 hp21 hp22 => by
      have hne12 : ∀ (i : Fin m₁) (j : Fin m₂), pts₁ i ≠ pts₂ j := fun i j hij =>
        hnot12 _ (hmem₁ i) (hij ▸ hmem₂ j)
      have h1 : (∑ k₁ : Fin (m₁ + m₂), ∑ k₂ : Fin (m₁ + m₂),
            if pts k₁ ≠ pts k₂ ∧ R • (pts k₁ : Amb d) ∈ E₁ ∪ E₂ ∧ R • (pts k₂ : Amb d) ∈ E₁ ∪ E₂
            then K (R • (pts k₁ : Amb d)) (R • (pts k₂ : Amb d)) else 0) =
          (∑ i₁ : Fin m₁, ∑ i₂ : Fin m₁, if pts₁ i₁ ≠ pts₁ i₂ ∧ R • (pts₁ i₁ : Amb d) ∈ E₁ ∧ R • (pts₁ i₂ : Amb d) ∈ E₁
            then K (R • (pts₁ i₁ : Amb d)) (R • (pts₁ i₂ : Amb d)) else 0) +
          (∑ j₁ : Fin m₂, ∑ j₂ : Fin m₂, if pts₂ j₁ ≠ pts₂ j₂ ∧ R • (pts₂ j₁ : Amb d) ∈ E₂ ∧ R • (pts₂ j₂ : Amb d) ∈ E₂
            then K (R • (pts₂ j₁ : Amb d)) (R • (pts₂ j₂ : Amb d)) else 0) +
          2 * (∑ i : Fin m₁, ∑ j : Fin m₂, if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
            then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) := by
        have hdrop : (∑ k₁ : Fin (m₁ + m₂), ∑ k₂ : Fin (m₁ + m₂),
              if pts k₁ ≠ pts k₂ ∧ R • (pts k₁ : Amb d) ∈ E₁ ∪ E₂ ∧ R • (pts k₂ : Amb d) ∈ E₁ ∪ E₂
              then K (R • (pts k₁ : Amb d)) (R • (pts k₂ : Amb d)) else 0) =
            ∑ k₁ : Fin (m₁ + m₂), ∑ k₂ : Fin (m₁ + m₂),
              if pts k₁ ≠ pts k₂ then K (R • (pts k₁ : Amb d)) (R • (pts k₂ : Amb d)) else 0 :=
          Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by
            simp only [hmem k₁, hmem k₂, and_true]
        rw [hdrop, hsum_split (fun a => ∑ k₂ : Fin (m₁ + m₂), if a ≠ pts k₂ then K (R • (a : Amb d)) (R • (pts k₂ : Amb d)) else 0)]
        have hinner : ∀ a : S d,
            (∑ k₂ : Fin (m₁ + m₂), if a ≠ pts k₂ then K (R • (a : Amb d)) (R • (pts k₂ : Amb d)) else 0) =
            (∑ i₂ : Fin m₁, if a ≠ pts₁ i₂ then K (R • (a : Amb d)) (R • (pts₁ i₂ : Amb d)) else 0) +
            ∑ j₂ : Fin m₂, if a ≠ pts₂ j₂ then K (R • (a : Amb d)) (R • (pts₂ j₂ : Amb d)) else 0 :=
          fun a => hsum_split (fun b => if a ≠ b then K (R • (a : Amb d)) (R • (b : Amb d)) else 0)
        simp_rw [hinner]
        have hswap_21 : (∑ j : Fin m₂, ∑ i : Fin m₁, if pts₂ j ≠ pts₁ i then K (R • (pts₂ j : Amb d)) (R • (pts₁ i : Amb d)) else 0) =
            ∑ i : Fin m₁, ∑ j : Fin m₂, if pts₁ i ≠ pts₂ j then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            split_ifs with h₁ h₂
            · exact hK_symm _ _
            · exact absurd (hne12 i j) h₂
            · exact absurd (hne12 i j).symm h₁
            · rfl
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap_21]
        have ha1 : (∑ i₁ : Fin m₁, ∑ i₂ : Fin m₁, if pts₁ i₁ ≠ pts₁ i₂ ∧ R • (pts₁ i₁ : Amb d) ∈ E₁ ∧ R • (pts₁ i₂ : Amb d) ∈ E₁
              then K (R • (pts₁ i₁ : Amb d)) (R • (pts₁ i₂ : Amb d)) else 0) =
            ∑ i₁ : Fin m₁, ∑ i₂ : Fin m₁, if pts₁ i₁ ≠ pts₁ i₂ then K (R • (pts₁ i₁ : Amb d)) (R • (pts₁ i₂ : Amb d)) else 0 :=
          Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by
            dsimp only [R]; simp only [hmem₁ i₁, hmem₁ i₂, and_true]
        have ha2 : (∑ j₁ : Fin m₂, ∑ j₂ : Fin m₂, if pts₂ j₁ ≠ pts₂ j₂ ∧ R • (pts₂ j₁ : Amb d) ∈ E₂ ∧ R • (pts₂ j₂ : Amb d) ∈ E₂
              then K (R • (pts₂ j₁ : Amb d)) (R • (pts₂ j₂ : Amb d)) else 0) =
            ∑ j₁ : Fin m₂, ∑ j₂ : Fin m₂, if pts₂ j₁ ≠ pts₂ j₂ then K (R • (pts₂ j₁ : Amb d)) (R • (pts₂ j₂ : Amb d)) else 0 :=
          Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by
            dsimp only [R]; simp only [hmem₂ j₁, hmem₂ j₂, and_true]
        have ha12 : (∑ i : Fin m₁, ∑ j : Fin m₂, if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
              then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) =
            ∑ i : Fin m₁, ∑ j : Fin m₂, if pts₁ i ≠ pts₂ j then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            dsimp only [R]; simp only [hmem₁ i, hmem₂ j, and_true]
        rw [ha1, ha2, ha12]; ring
      have h2_each : ∀ a : S d,
          (∫ y : S d, (E₁ ∪ E₂).indicator (K (R • (a : Amb d))) (R • (y : Amb d)) ∂(sigma d)) =
          (∫ y : S d, E₁.indicator (K (R • (a : Amb d))) (R • (y : Amb d)) ∂(sigma d)) +
          ∫ y : S d, E₂.indicator (K (R • (a : Amb d))) (R • (y : Amb d)) ∂(sigma d) := fun a => by
        have hind : (fun y : S d => (E₁ ∪ E₂).indicator (K (R • (a : Amb d))) (R • (y : Amb d))) =
            fun y : S d => E₁.indicator (K (R • (a : Amb d))) (R • (y : Amb d)) +
              E₂.indicator (K (R • (a : Amb d))) (R • (y : Amb d)) :=
          funext fun y => congr_fun (Set.indicator_union_of_disjoint hdisj _) _
        rw [hind, integral_add (hi1 a) (hi2 a)]
      have h3_each : ∀ b : S d,
          (∫ y : S d, (E₁ ∪ E₂).indicator (fun a => K a (R • (b : Amb d))) (R • (y : Amb d)) ∂(sigma d)) =
          (∫ y : S d, E₁.indicator (fun a => K a (R • (b : Amb d))) (R • (y : Amb d)) ∂(sigma d)) +
          ∫ y : S d, E₂.indicator (fun a => K a (R • (b : Amb d))) (R • (y : Amb d)) ∂(sigma d) := fun b => by
        have hind : (fun y : S d => (E₁ ∪ E₂).indicator (fun a => K a (R • (b : Amb d))) (R • (y : Amb d))) =
            fun y : S d => E₁.indicator (fun a => K a (R • (b : Amb d))) (R • (y : Amb d)) +
              E₂.indicator (fun a => K a (R • (b : Amb d))) (R • (y : Amb d)) :=
          funext fun y => congr_fun (Set.indicator_union_of_disjoint hdisj _) _
        rw [hind, integral_add (hi1' b) (hi2' b)]
      have hrev_int : ∀ (S_0 : Set (Amb d)) (a : S d),
          (∫ y : S d, S_0.indicator (fun x => K x (R • (a : Amb d))) (R • (y : Amb d)) ∂(sigma d)) =
          ∫ y : S d, S_0.indicator (K (R • (a : Amb d))) (R • (y : Amb d)) ∂(sigma d) := fun S_0 a =>
        integral_congr_ae (Eventually.of_forall fun y => by
          dsimp only; by_cases hy : R • (y : Amb d) ∈ S_0
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hK_symm]
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy])
      have h2 : (∑ k : Fin (m₁ + m₂), (E₁ ∪ E₂).indicator (fun a => ∫ y : S d, (E₁ ∪ E₂).indicator (K a) (R • (y : Amb d)) ∂(sigma d))
            (R • (pts k : Amb d))) =
          (∑ i : Fin m₁, E₁.indicator (fun a => ∫ y : S d, E₁.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) +
          (∑ i : Fin m₁, E₁.indicator (fun a => ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) +
          (∑ j : Fin m₂, E₂.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) +
          (∑ j : Fin m₂, E₂.indicator (fun a => ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) := by
        have hL : (∑ k : Fin (m₁ + m₂), (E₁ ∪ E₂).indicator (fun a => ∫ y : S d, (E₁ ∪ E₂).indicator (K a) (R • (y : Amb d)) ∂(sigma d))
              (R • (pts k : Amb d))) =
            ∑ k : Fin (m₁ + m₂), ∫ y : S d, (E₁ ∪ E₂).indicator (K (R • (pts k : Amb d))) (R • (y : Amb d)) ∂(sigma d) :=
          Finset.sum_congr rfl fun k _ => Set.indicator_of_mem (hmem k) _
        rw [hL, hsum_split (fun a => ∫ y : S d, (E₁ ∪ E₂).indicator (K (R • (a : Amb d))) (R • (y : Amb d)) ∂(sigma d))]
        simp_rw [h2_each, Finset.sum_add_distrib]
        have hs1 : (∑ i : Fin m₁, E₁.indicator (fun a => ∫ y : S d, E₁.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) =
            ∑ i : Fin m₁, ∫ y : S d, E₁.indicator (K (R • (pts₁ i : Amb d))) (R • (y : Amb d)) ∂(sigma d) :=
          Finset.sum_congr rfl fun i _ => Set.indicator_of_mem (hmem₁ i) _
        have hs2 : (∑ i : Fin m₁, E₁.indicator (fun a => ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) =
            ∑ i : Fin m₁, ∫ y : S d, E₂.indicator (K (R • (pts₁ i : Amb d))) (R • (y : Amb d)) ∂(sigma d) :=
          Finset.sum_congr rfl fun i _ => Set.indicator_of_mem (hmem₁ i) _
        have hs3 : (∑ j : Fin m₂, E₂.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) =
            ∑ j : Fin m₂, ∫ y : S d, E₁.indicator (K (R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d) :=
          Finset.sum_congr rfl fun j _ => by rw [Set.indicator_of_mem (hmem₂ j), hrev_int E₁ (pts₂ j)]
        have hs4 : (∑ j : Fin m₂, E₂.indicator (fun a => ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) =
            ∑ j : Fin m₂, ∫ y : S d, E₂.indicator (K (R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d) :=
          Finset.sum_congr rfl fun j _ => Set.indicator_of_mem (hmem₂ j) _
        rw [hs1, hs2, hs3, hs4]; ring
      have h3 : (∑ k : Fin (m₁ + m₂), (E₁ ∪ E₂).indicator (fun b => ∫ y : S d, (E₁ ∪ E₂).indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d))
            (R • (pts k : Amb d))) =
          (∑ i : Fin m₁, E₁.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) +
          (∑ i : Fin m₁, E₁.indicator (fun a => ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) +
          (∑ j : Fin m₂, E₂.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) +
          (∑ j : Fin m₂, E₂.indicator (fun b => ∫ y : S d, E₂.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) := by
        have hL : (∑ k : Fin (m₁ + m₂), (E₁ ∪ E₂).indicator (fun b => ∫ y : S d, (E₁ ∪ E₂).indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d))
              (R • (pts k : Amb d))) =
            ∑ k : Fin (m₁ + m₂), ∫ y : S d, (E₁ ∪ E₂).indicator (fun a => K a (R • (pts k : Amb d))) (R • (y : Amb d)) ∂(sigma d) :=
          Finset.sum_congr rfl fun k _ => Set.indicator_of_mem (hmem k) _
        rw [hL, hsum_split (fun b => ∫ y : S d, (E₁ ∪ E₂).indicator (fun a => K a (R • (b : Amb d))) (R • (y : Amb d)) ∂(sigma d))]
        simp_rw [h3_each, Finset.sum_add_distrib]
        have hs1 : (∑ i : Fin m₁, E₁.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) =
            ∑ i : Fin m₁, ∫ y : S d, E₁.indicator (fun a => K a (R • (pts₁ i : Amb d))) (R • (y : Amb d)) ∂(sigma d) :=
          Finset.sum_congr rfl fun i _ => Set.indicator_of_mem (hmem₁ i) _
        have hs2 : (∑ i : Fin m₁, E₁.indicator (fun a => ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) =
            ∑ i : Fin m₁, ∫ y : S d, E₂.indicator (fun a => K a (R • (pts₁ i : Amb d))) (R • (y : Amb d)) ∂(sigma d) :=
          Finset.sum_congr rfl fun i _ => by rw [Set.indicator_of_mem (hmem₁ i), hrev_int E₂ (pts₁ i)]
        have hs3 : (∑ j : Fin m₂, E₂.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) =
            ∑ j : Fin m₂, ∫ y : S d, E₁.indicator (fun a => K a (R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d) :=
          Finset.sum_congr rfl fun j _ => Set.indicator_of_mem (hmem₂ j) _
        have hs4 : (∑ j : Fin m₂, E₂.indicator (fun b => ∫ y : S d, E₂.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) =
            ∑ j : Fin m₂, ∫ y : S d, E₂.indicator (fun a => K a (R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d) :=
          Finset.sum_congr rfl fun j _ => Set.indicator_of_mem (hmem₂ j) _
        rw [hs1, hs2, hs3, hs4]; ring
      have h4_swap : (∫ y₁ : S d, ∫ y₂ : S d, E₂.indicator (fun a => E₁.indicator (K a) (R • (y₂ : Amb d)))
            (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) =
          ∫ y₁ : S d, ∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d)))
            (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) := by
        rw [MeasureTheory.integral_integral_swap hp21]
        refine integral_congr_ae (Eventually.of_forall fun y₂ => integral_congr_ae (Eventually.of_forall fun y₁ => ?_))
        dsimp only
        by_cases h1y : R • (y₁ : Amb d) ∈ E₂
        · by_cases h2y : R • (y₂ : Amb d) ∈ E₁
          · rw [Set.indicator_of_mem h1y, Set.indicator_of_mem h2y, Set.indicator_of_mem h2y, Set.indicator_of_mem h1y, hK_symm]
          · rw [Set.indicator_of_mem h1y, Set.indicator_of_notMem h2y, Set.indicator_of_notMem h2y]
        · by_cases h2y : R • (y₂ : Amb d) ∈ E₁
          · rw [Set.indicator_of_notMem h1y, Set.indicator_of_mem h2y, Set.indicator_of_notMem h1y]
          · rw [Set.indicator_of_notMem h1y, Set.indicator_of_notMem h2y]
      have h4 : (∫ y₁ : S d, ∫ y₂ : S d, (E₁ ∪ E₂).indicator (fun a => (E₁ ∪ E₂).indicator (K a) (R • (y₂ : Amb d)))
            (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) =
          (∫ y₁ : S d, ∫ y₂ : S d, E₁.indicator (fun a => E₁.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) +
          (∫ y₁ : S d, ∫ y₂ : S d, E₂.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) +
          2 * (∫ y₁ : S d, ∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) := by
        have hsum_in : ∀ y₁ : S d,
            (∫ y₂ : S d, (E₁ ∪ E₂).indicator (fun a => (E₁ ∪ E₂).indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d)) =
            (∫ y₂ : S d, E₁.indicator (fun a => E₁.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d)) +
            (∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d)) +
            ((∫ y₂ : S d, E₂.indicator (fun a => E₁.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d)) +
             (∫ y₂ : S d, E₂.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d))) := fun y₁ => by
          by_cases hy1 : R • (y₁ : Amb d) ∈ E₁
          · have hny2 := hnot12 _ hy1
            simp only [Set.indicator_of_mem (Set.mem_union_left E₂ hy1), Set.indicator_of_mem hy1,
              Set.indicator_of_notMem hny2, integral_zero, add_zero]
            exact h2_each y₁
          · by_cases hy2 : R • (y₁ : Amb d) ∈ E₂
            · simp only [Set.indicator_of_mem (Set.mem_union_right E₁ hy2), Set.indicator_of_mem hy2,
                Set.indicator_of_notMem hy1, integral_zero, zero_add]
              exact h2_each y₁
            · simp [Set.indicator_of_notMem (show R • (y₁ : Amb d) ∉ E₁ ∪ E₂ from fun h => h.elim hy1 hy2),
                Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
        simp_rw [hsum_in]
        have hp11' : Integrable (fun y₁ : S d => ∫ y₂ : S d, E₁.indicator (fun a => E₁.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d)) (sigma d) := hp11.integral_prod_left
        have hp12' : Integrable (fun y₁ : S d => ∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d)) (sigma d) := hp12.integral_prod_left
        have hp21' : Integrable (fun y₁ : S d => ∫ y₂ : S d, E₂.indicator (fun a => E₁.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d)) (sigma d) := hp21.integral_prod_left
        have hp22' : Integrable (fun y₁ : S d => ∫ y₂ : S d, E₂.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d)) (sigma d) := hp22.integral_prod_left
        have h12' : Integrable (fun y₁ : S d =>
            (∫ y₂ : S d, E₁.indicator (fun a => E₁.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d)) +
            (∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d))) (sigma d) := hp11'.add hp12'
        have h21' : Integrable (fun y₁ : S d =>
            (∫ y₂ : S d, E₂.indicator (fun a => E₁.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d)) +
            (∫ y₂ : S d, E₂.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d))) (sigma d) := hp21'.add hp22'
        rw [integral_add h12' h21', integral_add hp11' hp12', integral_add hp21' hp22', h4_swap]
        ring
      have hcombine : ∀ a1 a2 a12 b1 b2 b12 b21 c1 c2 d1 d2 d12 : ℝ,
          ((a1 + a2) + 2 * a12) - (N : ℝ) * (((b1 + b12) + b21) + b2) -
          (N : ℝ) * (((c1 + b12) + b21) + c2) + (N : ℝ) ^ 2 * ((d1 + d2) + 2 * d12) =
          (a1 - (N : ℝ) * b1 - (N : ℝ) * c1 + (N : ℝ) ^ 2 * d1) +
          (a2 - (N : ℝ) * b2 - (N : ℝ) * c2 + (N : ℝ) ^ 2 * d2) +
          2 * (a12 - (N : ℝ) * b12 - (N : ℝ) * b21 + (N : ℝ) ^ 2 * d12) :=
        fun _ _ _ _ _ _ _ _ _ _ _ _ => by ring
      unfold ptsDoubleOn; dsimp only
      change _ - _ - _ + _ = _
      rw [← hcombine]
      congr 1; congr 1; congr 1
      · dsimp only [R] at h1; convert h1
      · exact congrArg ((N : ℝ) * ·) h2
      · exact congrArg ((N : ℝ) * ·) h3
      · exact congrArg ((N : ℝ) ^ 2 * ·) h4
  exact ⟨hinj, hmem, heval, hdbl⟩

/-! ## Section 2: Rank-Two Volume-Preserving Deformation Bound -/

/-- Separation of pushforward points `pts₁` on `B'` from `c_sep`-separation of `x`. -/
private lemma deform_piece_pushforward_sep {d N n₁ : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → S d} {pts₁ : Fin n₁ → S d}
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W δ c_sep : ℝ} (_hW_pos : 0 < W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hδ : |δ| ≤ deformDelta0 d hd) (hinj₁ : Function.Injective pts₁)
    (hsep_x : ∀ i j : Fin N, i ≠ j →
      c_sep ≤ ‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (x i : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (x j : Amb d)‖)
    (hsum₁ : ∀ f : Amb d → ℝ,
      let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      let B : Set (Amb d) := deformPiece d hd z U R W δ
      ∑ k : Fin n₁, f (R • (pts₁ k : Amb d)) =
        ∑ l : Fin N, B.indicator (f ∘ eaDeformExt hd hz hUz R δ) (R • (x l : Amb d))) :
    ∀ i j : Fin n₁, i ≠ j →
      c_sep / 2 ≤ ‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ j : Amb d)‖ := by
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let D : Set (Amb d) := eaBall d z U R W
  let B : Set (Amb d) := deformPiece d hd z U R W δ
  have hR : 0 < R := scaleR_pos hN
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR, hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
  have hB_sub : B ⊆ D := deformPiece_subset_eaBall hd z U R W δ
  have hD_dist : ∀ y ∈ D, ‖y - R • z‖ ≤ 2 * W := fun y hy => eaBall_dist_le hd hz hUz hR hW_le_cea hy
  intro i j hij
  have hpre : ∀ k : Fin n₁, ∃ l : Fin N, R • (x l : Amb d) ∈ B ∧
      eaDeformExt hd hz hUz R δ (R • (x l : Amb d)) = R • (pts₁ k : Amb d) := fun k => by
    by_contra hno; push Not at hno
    have h1 := hsum₁ (fun a => if a = R • (pts₁ k : Amb d) then (1 : ℝ) else 0)
    dsimp only at h1
    have hL : (∑ k' : Fin n₁, if R • (pts₁ k' : Amb d) = R • (pts₁ k : Amb d) then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single k (fun k' _ hne => by
        simp only [ite_eq_right_iff]; intro heq
        exact absurd (hinj₁ (Subtype.ext (smul_right_injective (Amb d) hR.ne' heq))) hne)
        (fun h => absurd (Finset.mem_univ k) h)]; simp
    have hR0 : (∑ l : Fin N, B.indicator ((fun a => if a = R • (pts₁ k : Amb d) then (1 : ℝ) else 0) ∘
          eaDeformExt hd hz hUz R δ) (R • (x l : Amb d))) = 0 :=
      Finset.sum_eq_zero fun l _ => by
        by_cases hl : R • (x l : Amb d) ∈ B
        · rw [Set.indicator_of_mem hl]; simp [hno l hl]
        · rw [Set.indicator_of_notMem hl]
    linarith only [h1, hL, hR0]
  obtain ⟨li, hliB, hli_eq⟩ := hpre i
  obtain ⟨lj, hljB, hlj_eq⟩ := hpre j
  have hne_l : li ≠ lj := fun h => hij (hinj₁ (Subtype.ext (smul_right_injective (Amb d) hR.ne' (by
    change R • (pts₁ i : Amb d) = R • (pts₁ j : Amb d); rw [← hli_eq, h, hlj_eq]))))
  have hbil := (eaDeformExt_bilip hd hz hUz hR hδ (a := R • (x li : Amb d)) (b := R • (x lj : Amb d))
    (by nlinarith only [hD_dist _ (hB_sub hliB), hWR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR])
    (by nlinarith only [hD_dist _ (hB_sub hljB), hWR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR])).1
  rw [hli_eq, hlj_eq] at hbil
  linarith only [hbil, hsep_x li lj hne_l]

/-- Collar separation lemma: non-collar points in `D` are at least `c_sep / 2` from `Dᶜ` (within `4 * W`)
and non-collar points in `B'` are at least `c_sep / 2` from `D \ B'`. -/
private lemma deform_collar_sep {d : ℕ} (hd : 2 ≤ d)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {R W δ c_sep : ℝ} (hR : 0 < R) (hW1 : 1 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R)
    (hδ : |δ| ≤ deformDelta0 d hd) (hc_sep : 0 < c_sep) :
    let D : Set (Amb d) := eaBall d z U R W
    let B' : Set (Amb d) := deformPiece d hd z U R W (-δ)
    let A' : Fin 1 → (Ed d ≃L[ℝ] Ed d) := fun _ => diagExpEquiv d hd (-δ)
    let K_col : ℝ := 4 * c_sep + 4 * c_sep ^ 2
    let inCollar : Amb d → Prop := fun y =>
      ∃ q : Fin 2, |‖extEllipsoids A' q (Part4aEqualAreaAndDiv.eaChartInv d z U R y)‖ ^ 2 - W ^ 2| ≤ K_col * W
    (∀ (y : Amb d) (w : S d), y ∈ D → ¬inCollar y →
      R • (w : Amb d) ∉ D → ‖R • (w : Amb d) - R • z‖ ≤ 4 * W → c_sep / 2 ≤ ‖y - R • (w : Amb d)‖) ∧
    (∀ (y₁ y₂ : Amb d), y₁ ∈ B' → y₂ ∈ D \ B' → ¬inCollar y₁ → c_sep / 2 ≤ ‖y₁ - y₂‖) := by
  intro D B' A' K_col inCollar
  have hW_pos : 0 < W := by linarith
  have hδ_neg : |-δ| ≤ deformDelta0 d hd := by rwa [abs_neg]
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR, hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
  have hB'_sub : B' ⊆ D := deformPiece_subset_eaBall hd z U R W (-δ)
  have hA'_bil : ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A' 0 u‖ ∧ ‖A' 0 u‖ ≤ 2 * ‖u‖ :=
    fun u => diagExpEquiv_bilip hd (hδ_neg.trans (deformDelta0_spec hd).2.1) u
  constructor
  · intro y w hyD hnc hwDc hw4
    by_contra hlt; push Not at hlt
    apply hnc
    obtain ⟨u, hu, hu_eq⟩ := hyD
    have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hinv_u : Part4aEqualAreaAndDiv.eaChartInv d z U R y = u := by
      rw [← hu_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [huW, hW_le_cea])
    have hw_norm : ‖R • (w : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mem_sphere_zero_iff_norm.mp w.2, mul_one]
    have hw_close : ‖R • (w : Amb d) - R • z‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by
      nlinarith only [hw4, hWR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
    obtain ⟨hw_chart, hw_u_lt⟩ := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR hw_norm hw_close
    let u' := Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (w : Amb d))
    have hu'_gt : W < ‖u'‖ := by
      by_contra hle; push Not at hle
      exact hwDc ⟨u', by simpa [Metric.mem_closedBall, dist_zero_right] using hle, hw_chart⟩
    have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR (u := u) (v := u')
      (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [huW, hW_le_cea])
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact hw_u_lt.le)).1
    rw [hu_eq, hw_chart] at hbil
    have htri : ‖u'‖ ≤ ‖u‖ + ‖u - u'‖ := by
      have := norm_add_le u (u' - u); rw [add_sub_cancel, norm_sub_rev] at this; exact this
    have hdiff_le : W - ‖u‖ ≤ c_sep := by linarith only [hu'_gt, htri, hbil, hlt]
    refine ⟨0, ?_⟩
    simp only [extEllipsoids, Fin.cons_zero, ContinuousLinearEquiv.refl_apply, hinv_u]
    rw [show ‖u‖ ^ 2 - W ^ 2 = -(W - ‖u‖) * (W + ‖u‖) by ring, abs_mul, abs_neg,
      abs_of_nonneg (by linarith only [huW]), abs_of_nonneg (add_nonneg hW_pos.le (norm_nonneg u))]
    calc (W - ‖u‖) * (W + ‖u‖) ≤ c_sep * (2 * W) :=
          mul_le_mul hdiff_le (by linarith only [huW]) (add_nonneg hW_pos.le (norm_nonneg u)) hc_sep.le
      _ = (2 * c_sep) * W := by ring
      _ ≤ K_col * W := mul_le_mul_of_nonneg_right (by dsimp only [K_col]; linarith only [hc_sep, sq_nonneg c_sep]) hW_pos.le
  · intro y₁ y₂ hy₁ hy₂ hnc₁
    by_contra hlt; push Not at hlt
    apply hnc₁
    obtain ⟨u₁, hu₁, hu₁_eq⟩ := hB'_sub hy₁
    obtain ⟨u₂, hu₂, hu₂_eq⟩ := hy₂.1
    have hu₁W : ‖u₁‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₁
    have hu₂W : ‖u₂‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₂
    have hinv₁ : Part4aEqualAreaAndDiv.eaChartInv d z U R y₁ = u₁ := by
      rw [← hu₁_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hu₁W, hW_le_cea])
    have hA1 : ‖A' 0 u₁‖ ≤ W := by
      change ‖diagExpEquiv d hd (-δ) u₁‖ ≤ W
      exact (mem_deformPiece_iff hd hz hUz hR hW_le_cea (t := -δ) hu₁W).mp (hu₁_eq.symm ▸ hy₁)
    have hA2 : W < ‖A' 0 u₂‖ := by
      by_contra hle; push Not at hle
      have hle' : ‖diagExpEquiv d hd (-δ) u₂‖ ≤ W := hle
      exact hy₂.2 (hu₂_eq ▸ (mem_deformPiece_iff hd hz hUz hR hW_le_cea (t := -δ) hu₂W).mpr hle')
    have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR (u := u₁) (v := u₂)
      (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hu₁W, hW_le_cea])
      (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hu₂W, hW_le_cea])).1
    rw [hu₁_eq, hu₂_eq] at hbil
    have hAb := (hA'_bil (u₂ - u₁)).2
    rw [map_sub, norm_sub_rev u₂ u₁] at hAb
    have htri : ‖A' 0 u₂‖ ≤ ‖A' 0 u₁‖ + ‖A' 0 u₂ - A' 0 u₁‖ := by
      have := norm_add_le (A' 0 u₁) (A' 0 u₂ - A' 0 u₁); rw [add_sub_cancel] at this; exact this
    have hdiff_le : W - ‖A' 0 u₁‖ ≤ 2 * c_sep := by linarith only [hA2, htri, hAb, hbil, hlt]
    refine ⟨Fin.succ 0, ?_⟩
    simp only [extEllipsoids, Fin.cons_succ, hinv₁]
    change |‖A' 0 u₁‖ ^ 2 - W ^ 2| ≤ K_col * W
    rw [show ‖A' 0 u₁‖ ^ 2 - W ^ 2 = -(W - ‖A' 0 u₁‖) * (W + ‖A' 0 u₁‖) by ring, abs_mul, abs_neg,
      abs_of_nonneg (by linarith only [hA1]), abs_of_nonneg (add_nonneg hW_pos.le (norm_nonneg _))]
    calc (W - ‖A' 0 u₁‖) * (W + ‖A' 0 u₁‖) ≤ (2 * c_sep) * (2 * W) :=
          mul_le_mul hdiff_le (by linarith only [hA1]) (add_nonneg hW_pos.le (norm_nonneg _)) (by linarith only [hc_sep])
      _ = (4 * c_sep) * W := by ring
      _ ≤ K_col * W := mul_le_mul_of_nonneg_right (by dsimp only [K_col]; linarith only [sq_nonneg c_sep]) hW_pos.le

/-- Build the collar-trimmed two-piece competitor `pts_comp` inside `D = B' ∪ (D \ B')` and bound
its local energy in terms of the deformed `B` piece and the untransformed `D \ B` piece. -/
private lemma rankTwo_deform_build_competitor {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hp_hi : p < 1) (m_ord : ℕ)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ (C_Z C_drop C_comp_diff : ℝ), 0 < C_Z ∧ 0 < C_drop ∧ 0 < C_comp_diff ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {δ : ℝ} (_ : |δ| ≤ deformDelta0 d hd),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let D : Set (Amb d) := eaBall d z U R W
        let B : Set (Amb d) := deformPiece d hd z U R W δ
        let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
        ∃ (m_c : ℕ) (pts_comp : Fin m_c → S d),
          Function.Injective pts_comp ∧
          (∀ k, R • (pts_comp k : Amb d) ∈ D) ∧
          (∀ k₁ k₂, k₁ ≠ k₂ → c_sep / 2 ≤ ‖R • (pts_comp k₁ : Amb d) - R • (pts_comp k₂ : Amb d)‖) ∧
          (∀ k (j : Fin N), R • (x j : Amb d) ∉ D → ‖R • (x j : Amb d) - R • z‖ ≤ 4 * W →
            c_sep / 2 ≤ ‖R • (pts_comp k : Amb d) - R • (x j : Amb d)‖) ∧
          HasClippedCount d N m_c pts_comp p m_ord C_Z D ∧
          |((m_c : ℕ) : ℝ) - ((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D)).card : ℝ)| ≤
            2 * C_drop * W ^ ((d : ℝ) - 1) ∧
          localEnergy d N m_c pts_comp D s ≤
            ptsDoubleOn d N N N x x B B (fun a b =>
              ‖eaDeformExt hd hz hUz R δ a - eaDeformExt hd hz hUz R δ b‖ ^ (-s)) +
            localEnergy d N N x (D \ B) s +
            C_comp_diff * energyErr d a_exp W := by
  have hp_le_d : p ≤ (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let K_col : ℝ := 4 * c_sep + 4 * c_sep ^ 2
  have hKcol_nn : 0 ≤ K_col := by positivity
  obtain ⟨C_ball, hC_ball, hball_cc⟩ := clipped_count_eaBall hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_cut, hC_cut, hcut⟩ := clipped_count_ellipsoidCut hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc 1
  obtain ⟨C_push, hC_push, hpush_cc⟩ := hasClippedCount_deformPiece_pushforward hd (p := p) hp_le_d m_ord
  obtain ⟨C_drop, hC_drop, hdrop_cc⟩ := hasClippedCount_trim_collar hd hp_hi (show 0 < c_sep / 2 by positivity) hKcol_nn m_ord 1
  obtain ⟨C_trim, hC_trim, htrim_bd⟩ := trim_collar_energy_cost hd hs_gt hsd hp_lo hp_hi (show 0 < c_sep / 2 by positivity) hKcol_nn m_ord 1
  obtain ⟨C_cross, hC_cross, hcross_bd⟩ := ptsDoubleOn_riesz_near_cross_bound hd hs_gt hsd hp_lo (show 0 < c_sep / 2 by positivity) m_ord 1
  let C₁_cc : ℝ := C_push * C_cut + C_drop
  let C₂_cc : ℝ := C_ball + C_cut + C_drop
  let C_Z : ℝ := C₁_cc + C₂_cc
  let C_comp_diff : ℝ := C_trim * (C_push * C_cut + 1) + C_trim * (C_ball + C_cut + 1) + 2 * C_cross * (C₁_cc * C₂_cc + 1)
  refine ⟨C_Z, C_drop, C_comp_diff, by positivity, by positivity, by positivity,
    fun {N x} hcfg {z} hz {U} hUz {W} hW1 hWR {δ} hδ => ?_⟩
  intro R D B a_exp
  have hR : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hWR' : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R := hWR
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR', hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
  have hD_cc : HasClippedCount d N N x p m_ord C_ball D := hball_cc hcfg hz hUz hW1 hWR
  have hD_meas : MeasurableSet D := hD_cc.1
  have hD_dist : ∀ y ∈ D, ‖y - R • z‖ ≤ 2 * W := fun y hy => eaBall_dist_le hd hz hUz hR hW_le_cea hy
  let B' : Set (Amb d) := deformPiece d hd z U R W (-δ)
  have hδ_neg : |-δ| ≤ deformDelta0 d hd := by rwa [abs_neg]
  have hB_sub : B ⊆ D := deformPiece_subset_eaBall hd z U R W δ
  have hB'_sub : B' ⊆ D := deformPiece_subset_eaBall hd z U R W (-δ)
  have hB_cc : HasClippedCount d N N x p m_ord C_cut B :=
    hcut hcfg hz hUz hW1 hWR (fun _ => diagExpEquiv d hd δ) (fun _ => diagExpEquiv_det hd δ)
      (fun _ u => diagExpEquiv_bilip hd (hδ.trans (deformDelta0_spec hd).2.1) u)
  have hB'_cc_x : HasClippedCount d N N x p m_ord C_cut B' :=
    hcut hcfg hz hUz hW1 hWR (fun _ => diagExpEquiv d hd (-δ)) (fun _ => diagExpEquiv_det hd (-δ))
      (fun _ u => diagExpEquiv_bilip hd (hδ_neg.trans (deformDelta0_spec hd).2.1) u)
  have hDB_cc : HasClippedCount d N N x p m_ord (C_ball + C_cut) (D \ B) :=
    hasClippedCount_sdiff hD_cc hB_cc hB_sub
  have hB'_meas : MeasurableSet B' := hB'_cc_x.1
  -- Piece 1: pushforward of `x ∩ B` onto `B'` via `eaDeformExt δ`
  let I_B : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ B)
  obtain ⟨pts₁, hinj₁, hmem₁, hsum₁, heval₁, hdbl₁⟩ :=
    deformPiece_pushforward_exists hd hcfg.hN hz hUz hW_pos.le hWR hcfg.hmin.1 (δ := δ)
  have hpts₁_cc : HasClippedCount d N I_B.card pts₁ p m_ord (C_push * C_cut) B' :=
    hpush_cc hcfg.hN hz hUz hW1 hWR hδ heval₁ hB_cc
  have hpts₁_sep : ∀ i j : Fin I_B.card, i ≠ j → c_sep / 2 ≤ ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖ :=
    deform_piece_pushforward_sep hd hcfg.hN hz hUz hW_pos hWR hδ hinj₁
      (fun i j hij => sep_rescaled hcfg hij) hsum₁
  -- Piece 2: swap-isometry image of `x ∩ (D \ B)` onto `D \ B'`
  let I_DB : Finset (Fin N) := @Finset.filter (Fin N) (fun i : Fin N => R • (x i : Amb d) ∈ D \ B)
    (fun _ => Classical.propDecidable _) Finset.univ
  obtain ⟨hinj_DB, hmem_DB, heval_DB, hE_DB⟩ := restrict_pts_to_set (N := N) (pts := x) (D := D \ B) (s := s) hcfg.hmin.1
  let pts_DB : Fin I_DB.card → S d := fun k => x (I_DB.equivFin.symm k).1
  let S_iso : Amb d ≃ₗᵢ[ℝ] Amb d := swapAmbIso hd hz hUz
  have hS_img : S_iso '' (D \ B) = D \ B' := swapAmbIso_image_sdiff hd hz hUz hR hW_le_cea
  let pts₂_raw : Fin I_DB.card → S d := fun k => sphereEquivOfIsometry S_iso (pts_DB k)
  have hinj₂_raw : Function.Injective pts₂_raw := (sphereEquivOfIsometry S_iso).injective.comp hinj_DB
  have hmem₂_raw : ∀ k : Fin I_DB.card, R • (pts₂_raw k : Amb d) ∈ D \ B' := fun k => by
    rw [← hS_img]
    change R • S_iso (pts_DB k : Amb d) ∈ S_iso '' (D \ B)
    rw [← map_smul]; exact ⟨_, hmem_DB k, rfl⟩
  have hpts₂_raw_sep : ∀ i j : Fin I_DB.card, i ≠ j →
      c_sep / 2 ≤ ‖R • (pts₂_raw i : Amb d) - R • (pts₂_raw j : Amb d)‖ := fun i j hij => by
    have hdist : ‖R • (pts₂_raw i : Amb d) - R • (pts₂_raw j : Amb d)‖ =
        ‖R • (pts_DB i : Amb d) - R • (pts_DB j : Amb d)‖ := by
      change ‖R • S_iso (pts_DB i : Amb d) - R • S_iso (pts_DB j : Amb d)‖ = _
      rw [← map_smul, ← map_smul, ← map_sub, S_iso.norm_map]
    rw [hdist]
    have hne : (I_DB.equivFin.symm i).1 ≠ (I_DB.equivFin.symm j).1 := fun h =>
      hij (I_DB.equivFin.symm.injective (Subtype.ext h))
    linarith [sep_rescaled hcfg hne]
  have hpts_DB_cc : HasClippedCount d N I_DB.card pts_DB p m_ord (C_ball + C_cut) (D \ B) := by
    refine ⟨hDB_cc.1, hDB_cc.2.1, fun x₀ t B_a ψ hx₀ ht1 ht3 hBa hcd hsupp hbd => ?_⟩
    rw [heval_DB ψ]; exact hDB_cc.2.2 x₀ t B_a ψ hx₀ ht1 ht3 hBa hcd hsupp hbd
  have hpts₂_raw_cc : HasClippedCount d N I_DB.card pts₂_raw p m_ord (C_ball + C_cut) (D \ B') := by
    rw [← hS_img]; exact hasClippedCount_isometry hpts_DB_cc S_iso
  have hE₂_raw : localEnergy d N I_DB.card pts₂_raw (D \ B') s = localEnergy d N N x (D \ B) s := by
    rw [← hS_img, localEnergy_isometry S_iso pts_DB (D \ B), hE_DB]
  -- Trim collar points around `∂D` and `∂B'` using `A' := fun _ => diagExpEquiv d hd (-δ)`
  let A' : Fin 1 → (Ed d ≃L[ℝ] Ed d) := fun _ => diagExpEquiv d hd (-δ)
  have hA'_det : ∀ k : Fin 1, |LinearMap.det (A' k).toLinearMap| = 1 := fun _ => diagExpEquiv_det hd (-δ)
  have hA'_bil : ∀ k : Fin 1, ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A' k u‖ ∧ ‖A' k u‖ ≤ 2 * ‖u‖ :=
    fun _ u => diagExpEquiv_bilip hd (hδ_neg.trans (deformDelta0_spec hd).2.1) u
  let inCollar : Amb d → Prop := fun y =>
    ∃ q : Fin 2, |‖extEllipsoids A' q (Part4aEqualAreaAndDiv.eaChartInv d z U R y)‖ ^ 2 - W ^ 2| ≤ K_col * W
  let S_drop₁ : Finset (Fin I_B.card) := Finset.univ.filter (fun i => inCollar (R • (pts₁ i : Amb d)))
  let S_drop₂ : Finset (Fin I_DB.card) := Finset.univ.filter (fun j => inCollar (R • (pts₂_raw j : Amb d)))
  let K_keep₁ : Finset (Fin I_B.card) := S_drop₁ᶜ
  let K_keep₂ : Finset (Fin I_DB.card) := S_drop₂ᶜ
  let e₁ : {i : Fin I_B.card // i ∉ S_drop₁} ≃ Fin K_keep₁.card :=
    (Equiv.subtypeEquivRight fun i => by simp [K_keep₁]).trans K_keep₁.equivFin
  let e₂ : {j : Fin I_DB.card // j ∉ S_drop₂} ≃ Fin K_keep₂.card :=
    (Equiv.subtypeEquivRight fun j => by simp [K_keep₂]).trans K_keep₂.equivFin
  let pts₁' : Fin K_keep₁.card → S d := fun k => pts₁ (e₁.symm k).1
  let pts₂' : Fin K_keep₂.card → S d := fun k => pts₂_raw (e₂.symm k).1
  have hcol₁ : ∀ i ∈ S_drop₁, ‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts₁ i : Amb d))‖ ≤ W ∧
      inCollar (R • (pts₁ i : Amb d)) := fun i hi => by
    obtain ⟨u, hu, hu_eq⟩ := hB'_sub (hmem₁ i)
    have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hinv := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (u := u)
      (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [huW, hW_le_cea])
    exact ⟨by rw [← hu_eq, hinv]; exact huW, (Finset.mem_filter.mp hi).2⟩
  have hcol₂ : ∀ j ∈ S_drop₂, ‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts₂_raw j : Amb d))‖ ≤ W ∧
      inCollar (R • (pts₂_raw j : Amb d)) := fun j hj => by
    obtain ⟨u, hu, hu_eq⟩ := (hmem₂_raw j).1
    have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hinv := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR (u := u)
      (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [huW, hW_le_cea])
    exact ⟨by rw [← hu_eq, hinv]; exact huW, (Finset.mem_filter.mp hj).2⟩
  have hdrop₁ := hdrop_cc (pts₂ := pts₁') hcfg.hN hz hUz hW1 hWR A' hA'_det hA'_bil S_drop₁ hB'_sub hpts₁_cc hmem₁ hpts₁_sep hcol₁
    ⟨e₁, fun i => by dsimp only [pts₁']; rw [e₁.symm_apply_apply]⟩
  have hdrop₂ := hdrop_cc (pts₂ := pts₂') hcfg.hN hz hUz hW1 hWR A' hA'_det hA'_bil S_drop₂ Set.sdiff_subset hpts₂_raw_cc hmem₂_raw
    hpts₂_raw_sep hcol₂ ⟨e₂, fun j => by dsimp only [pts₂']; rw [e₂.symm_apply_apply]⟩
  have htrim₁ := htrim_bd (pts₂ := pts₁') hcfg.hN hz hUz hW1 hWR A' hA'_det hA'_bil S_drop₁ hB'_sub hpts₁_cc hmem₁ hpts₁_sep hcol₁
    ⟨e₁, fun i => by dsimp only [pts₁']; rw [e₁.symm_apply_apply]⟩
  have htrim₂ := htrim_bd (pts₂ := pts₂') hcfg.hN hz hUz hW1 hWR A' hA'_det hA'_bil S_drop₂ Set.sdiff_subset hpts₂_raw_cc hmem₂_raw
    hpts₂_raw_sep hcol₂ ⟨e₂, fun j => by dsimp only [pts₂']; rw [e₂.symm_apply_apply]⟩
  obtain ⟨hsep_notCollar_Dc, hsep_notCollar_seam⟩ :=
    deform_collar_sep hd hz hUz hR hW1 hWR' hδ hc_sep
  have hinj₁' : Function.Injective pts₁' := fun k₁ k₂ hk => e₁.symm.injective (Subtype.ext (hinj₁ hk))
  have hinj₂' : Function.Injective pts₂' := fun k₁ k₂ hk => e₂.symm.injective (Subtype.ext (hinj₂_raw hk))
  have hmem₁' : ∀ k : Fin K_keep₁.card, R • (pts₁' k : Amb d) ∈ B' := fun k => hmem₁ (e₁.symm k).1
  have hmem₂' : ∀ k : Fin K_keep₂.card, R • (pts₂' k : Amb d) ∈ D \ B' := fun k => hmem₂_raw (e₂.symm k).1
  have hnc₁' : ∀ k : Fin K_keep₁.card, ¬inCollar (R • (pts₁' k : Amb d)) := fun k h =>
    (e₁.symm k).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hnc₂' : ∀ k : Fin K_keep₂.card, ¬inCollar (R • (pts₂' k : Amb d)) := fun k h =>
    (e₂.symm k).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hD_eq' : D = B' ∪ (D \ B') := (Set.union_sdiff_cancel hB'_sub).symm
  obtain ⟨hinj_c, hmem_c, heval_c, hdbl_c⟩ := merge_two_piece_pts (N := N) disjoint_sdiff_self_right
    hinj₁' hinj₂' hmem₁' hmem₂'
  let pts_comp : Fin (K_keep₁.card + K_keep₂.card) → S d := fun k => Sum.elim pts₁' pts₂' (finSumFinEquiv.symm k)
  have hmem_cD : ∀ k, R • (pts_comp k : Amb d) ∈ D := fun k => hD_eq'.symm ▸ hmem_c k
  have hsep_c : ∀ k₁ k₂, k₁ ≠ k₂ → c_sep / 2 ≤ ‖R • (pts_comp k₁ : Amb d) - R • (pts_comp k₂ : Amb d)‖ := by
    intro k₁ k₂ hne
    dsimp only [pts_comp]
    cases h₁ : finSumFinEquiv.symm k₁ with
    | inl i₁ =>
      cases h₂ : finSumFinEquiv.symm k₂ with
      | inl i₂ =>
        rw [Sum.elim_inl, Sum.elim_inl]
        exact hpts₁_sep _ _ fun h => hne (finSumFinEquiv.symm.injective (by rw [h₁, h₂, congrArg Sum.inl (e₁.symm.injective (Subtype.ext h))]))
      | inr j₂ =>
        rw [Sum.elim_inl, Sum.elim_inr]
        exact hsep_notCollar_seam _ _ (hmem₁' i₁) (hmem₂' j₂) (hnc₁' i₁)
    | inr j₁ =>
      cases h₂ : finSumFinEquiv.symm k₂ with
      | inl i₂ =>
        rw [Sum.elim_inr, Sum.elim_inl, norm_sub_rev]
        exact hsep_notCollar_seam _ _ (hmem₁' i₂) (hmem₂' j₁) (hnc₁' i₂)
      | inr j₂ =>
        rw [Sum.elim_inr, Sum.elim_inr]
        exact hpts₂_raw_sep _ _ fun h => hne (finSumFinEquiv.symm.injective (by rw [h₁, h₂, congrArg Sum.inr (e₂.symm.injective (Subtype.ext h))]))
  have hsep_cx : ∀ k, ∀ j : Fin N, R • (x j : Amb d) ∉ D → ‖R • (x j : Amb d) - R • z‖ ≤ 4 * W →
      c_sep / 2 ≤ ‖R • (pts_comp k : Amb d) - R • (x j : Amb d)‖ := fun k j hjDc hj4 => by
    dsimp only [pts_comp]
    cases h : finSumFinEquiv.symm k with
    | inl i => rw [Sum.elim_inl]; exact hsep_notCollar_Dc _ (x j) (hB'_sub (hmem₁' i)) (hnc₁' i) hjDc hj4
    | inr l => rw [Sum.elim_inr]; exact hsep_notCollar_Dc _ (x j) (hmem₂' l).1 (hnc₂' l) hjDc hj4
  have hcomp_cc : HasClippedCount d N (K_keep₁.card + K_keep₂.card) pts_comp p m_ord C_Z D := by
    refine ⟨hD_meas, by positivity, fun x₀ t B_a ψ hx₀ ht1 ht3 hBa hcd hsupp hbd => ?_⟩
    rw [hD_eq', heval_c ψ (integrable_ite_sigma hB'_meas hcd.continuous)
      (integrable_ite_sigma (hD_meas.diff hB'_meas) hcd.continuous)]
    have h1 := hdrop₁.2.2.2 x₀ t B_a ψ hx₀ ht1 ht3 hBa hcd hsupp hbd
    have h2 := hdrop₂.2.2.2 x₀ t B_a ψ hx₀ ht1 ht3 hBa hcd hsupp hbd
    exact (abs_add_le _ _).trans (by dsimp only [C_Z, C₁_cc, C₂_cc]; linarith only [h1, h2])
  let m_D : ℕ := (Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D)).card
  have hmD_eq : m_D = I_B.card + I_DB.card := by
    have hpart : Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D) = I_B ∪ I_DB := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, I_B, I_DB, Set.mem_sdiff]
      exact ⟨fun hD => by by_cases hB : R • (x i : Amb d) ∈ B <;> [exact Or.inl hB; exact Or.inr ⟨hD, hB⟩],
        fun h => h.elim (fun hB => hB_sub hB) (fun hDB => hDB.1)⟩
    have hdisj_I : Disjoint I_B I_DB := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [I_B, I_DB, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff] at h1 h2
      exact h2.2 h1
    rw [show m_D = (I_B ∪ I_DB).card from congrArg Finset.card hpart, Finset.card_union_of_disjoint hdisj_I]
  have hcard₁ : K_keep₁.card + S_drop₁.card = I_B.card := by
    have h1 := Finset.card_add_card_compl S_drop₁
    simp only [Fintype.card_fin] at h1
    change S_drop₁.card + K_keep₁.card = I_B.card at h1; omega
  have hcard₂ : K_keep₂.card + S_drop₂.card = I_DB.card := by
    have h2 := Finset.card_add_card_compl S_drop₂
    simp only [Fintype.card_fin] at h2
    change S_drop₂.card + K_keep₂.card = I_DB.card at h2; omega
  have hr_le : |((K_keep₁.card + K_keep₂.card : ℕ) : ℝ) - (m_D : ℝ)| ≤ 2 * C_drop * W ^ ((d : ℝ) - 1) := by
    have heq_r : ((K_keep₁.card + K_keep₂.card : ℕ) : ℝ) - (m_D : ℝ) = -((S_drop₁.card : ℝ) + (S_drop₂.card : ℝ)) := by
      have hnat : K_keep₁.card + K_keep₂.card + (S_drop₁.card + S_drop₂.card) = m_D := by omega
      have hcast : (((K_keep₁.card + K_keep₂.card + (S_drop₁.card + S_drop₂.card) : ℕ) : ℝ)) = (m_D : ℝ) :=
        congrArg Nat.cast hnat
      push_cast at hcast ⊢; linarith only [hcast]
    rw [heq_r, abs_neg, abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    linarith only [hdrop₁.1, hdrop₂.1]
  have hK0_symm : ∀ a b : Amb d, ‖b - a‖ ^ (-s) = ‖a - b‖ ^ (-s) := fun a b => by rw [norm_sub_rev]
  have hK0_int : ∀ {E₁ E₂ : Set (Amb d)}, MeasurableSet E₁ → MeasurableSet E₂ →
      (∀ a : S d, Integrable (fun b : S d => E₂.indicator (fun y => ‖R • (a : Amb d) - y‖ ^ (-s)) (R • (b : Amb d))) (sigma d)) ∧
      (∀ b : S d, Integrable (fun a : S d => E₁.indicator (fun y => ‖y - R • (b : Amb d)‖ ^ (-s)) (R • (a : Amb d))) (sigma d)) ∧
      Integrable (fun p : S d × S d =>
        E₁.indicator (fun a => E₂.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) :=
    fun hE₁ hE₂ => integrable_riesz_prod_sigma (N := N) (K := fun a b : Amb d => ‖a - b‖ ^ (-s)) (M := 1)
      hd hcfg.hN hsd hE₁ hE₂
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s))
      zero_le_one (fun a b => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])
  have hI11 := hK0_int hB'_meas hB'_meas
  have hI12 := hK0_int hB'_meas (hD_meas.diff hB'_meas)
  have hI21 := hK0_int (hD_meas.diff hB'_meas) hB'_meas
  have hI22 := hK0_int (hD_meas.diff hB'_meas) (hD_meas.diff hB'_meas)
  have hE_comp_split : localEnergy d N (K_keep₁.card + K_keep₂.card) pts_comp D s =
      localEnergy d N K_keep₁.card pts₁' B' s + localEnergy d N K_keep₂.card pts₂' (D \ B') s +
      2 * ptsDoubleOn d N K_keep₁.card K_keep₂.card pts₁' pts₂' B' (D \ B') (fun a b => ‖a - b‖ ^ (-s)) := by
    unfold localEnergy
    conv_lhs => rw [hD_eq']
    exact hdbl_c (fun a b => ‖a - b‖ ^ (-s)) hK0_symm hI11.1 hI12.1 hI11.2.1 hI21.2.1 hI11.2.2 hI12.2.2 hI21.2.2 hI22.2.2
  have hcross_comp : |ptsDoubleOn d N K_keep₁.card K_keep₂.card pts₁' pts₂' B' (D \ B') (fun a b => ‖a - b‖ ^ (-s))| ≤
      C_cross * (C₁_cc * C₂_cc + 1) * energyErr d a_exp W := by
    have hcg : ptsDoubleOn d N K_keep₁.card K_keep₂.card pts₁' pts₂' B' (D \ B') (fun a b => ‖a - b‖ ^ (-s)) =
        ptsDoubleOn d N K_keep₁.card K_keep₂.card pts₁' pts₂' B' (D \ B')
          (fun a b => stressChi (‖a - b‖ / (2 : ℝ) ^ (dyadicN W)) * ‖a - b‖ ^ (-s)) := by
      refine ptsDoubleOn_congr (fun y₁ y₂ h1 h2 _ => ?_) hd
      have h4W : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 4 * W := by
        have htri := norm_add_le (R • (y₁ : Amb d) - R • z) (R • z - R • (y₂ : Amb d))
        rw [norm_sub_rev (R • z)] at htri; simp only [sub_add_sub_cancel] at htri
        linarith only [htri, hD_dist _ (hB'_sub h1), hD_dist _ h2.1]
      rw [stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (h4W.trans (dyadicN_ge hW1))), one_mul]
    rw [hcg]
    exact hcross_bd hcfg.hN hz hUz hW1 hWR A' hA'_det hA'_bil subset_rfl (fun y hy => hy.2)
      (fun i₁ i₂ hne _ _ => hpts₁_sep _ _ fun h => hne (e₁.symm.injective (Subtype.ext h)))
      (fun j₁ j₂ hne _ _ _ _ => hpts₂_raw_sep _ _ fun h => hne (e₂.symm.injective (Subtype.ext h)))
      (fun i j _ h1 h2 _ => hsep_notCollar_seam _ _ h1 h2 (hnc₁' i))
      hdrop₁.2 hdrop₂.2
  have hE₁_eq : localEnergy d N I_B.card pts₁ B' s =
      ptsDoubleOn d N N N x x B B (fun a b =>
        ‖eaDeformExt hd hz hUz R δ a - eaDeformExt hd hz hUz R δ b‖ ^ (-s)) :=
    hdbl₁ (fun a b => ‖a - b‖ ^ (-s))
  refine ⟨K_keep₁.card + K_keep₂.card, pts_comp, hinj_c, hmem_cD, hsep_c, hsep_cx, hcomp_cc, hr_le, ?_⟩
  dsimp only [C_comp_diff]
  linarith only [hE_comp_split, hE₂_raw, hE₁_eq,
    (abs_le.mp htrim₁).2, (abs_le.mp htrim₂).2, (abs_le.mp hcross_comp).2]

/-- One-sided competitor inequality for a rank-two volume-preserving deformation at small `|δ| ≤ deformDelta0`. -/
private lemma rankTwo_deform_one_sided {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hp_hi : p < 1) (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ (C_quad C_lin_err : ℝ), 0 < C_quad ∧ 0 < C_lin_err ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {δ : ℝ} (_ : |δ| ≤ deformDelta0 d hd),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let D : Set (Amb d) := eaBall d z U R W
        let a_exp : ℝ := 2 * p - ((d : ℝ) - s);
        -(δ * ptsDoubleOn d N N N x x D D (deformK1 hd z U R s)) ≤
          C_quad * δ ^ 2 * W ^ d + C_lin_err * energyErr d a_exp W := by
  obtain ⟨C_ball, hC_ball, hball_cc⟩ := clipped_count_eaBall hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_cut, hC_cut, hcut⟩ := clipped_count_ellipsoidCut hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc 1
  obtain ⟨C_Z, C_drop, C_comp_diff, hC_Z, hC_drop, hC_comp_diff, hbuild⟩ :=
    rankTwo_deform_build_competitor hd hs_gt hsd hp_lo hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_cross, hC_cross, hcross_bd⟩ := ptsDoubleOn_riesz_near_cross_bound hd hs_gt hsd hp_lo (show 0 < c_sep / 2 by positivity) m_ord 1
  obtain ⟨C_cmp, hC_cmp, hcmp_bd⟩ := competitor_energy_comparison hd hs_gt hsd hp_lo hp_hi m_ord hm_ord (show 0 < c_sep / 2 by positivity) (C_cov := C_cov) hC_sc
  obtain ⟨C_log, hC_log, hlog_bd⟩ := rpow_d_sub_one_mul_logFactor_le_energyErr hs_gt hsd hp_lo
  obtain ⟨C_tay, hC_tay, htay_bd⟩ := deform_taylor_energy_bound hd hs_gt hsd hp_lo hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_fv, hC_fv, hfv_bd⟩ := deform_first_var_ball_and_sdiff_bound hd hs_gt hsd hp_lo hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  let C_err_comp : ℝ :=
    C_comp_diff + 2 * C_cross * (C_cut * (C_ball + C_cut) + 1) +
    C_cmp * (C_Z + 1) * (1 + 2 * C_drop * C_log + 4 * C_drop ^ 2)
  let C_quad : ℝ := C_tay + C_fv
  let C_lin_err : ℝ := C_err_comp + C_fv
  refine ⟨C_quad, C_lin_err, by positivity, by positivity, fun {N x} hcfg {z} hz {U} hUz {W} hW1 hWR {δ} hδ => ?_⟩
  intro R D a_exp
  have hR : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hWR' : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R := hWR
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR', hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
  have hD_cc : HasClippedCount d N N x p m_ord C_ball D := hball_cc hcfg hz hUz hW1 hWR
  have hD_meas : MeasurableSet D := hD_cc.1
  have hD_dist : ∀ y ∈ D, ‖y - R • z‖ ≤ 2 * W := fun y hy => eaBall_dist_le hd hz hUz hR hW_le_cea hy
  have hcfg_half : SmoothCountConfig d N s p m_ord (c_sep / 2) C_cov C_sc x :=
    smoothCountConfig_of_le_sep hcfg (by positivity) (by linarith)
  let B : Set (Amb d) := deformPiece d hd z U R W δ
  have hB_sub : B ⊆ D := deformPiece_subset_eaBall hd z U R W δ
  have hB_cc : HasClippedCount d N N x p m_ord C_cut B :=
    hcut hcfg hz hUz hW1 hWR (fun _ => diagExpEquiv d hd δ) (fun _ => diagExpEquiv_det hd δ)
      (fun _ u => diagExpEquiv_bilip hd (hδ.trans (deformDelta0_spec hd).2.1) u)
  have hDB_cc : HasClippedCount d N N x p m_ord (C_ball + C_cut) (D \ B) :=
    hasClippedCount_sdiff hD_cc hB_cc hB_sub
  have hB_meas : MeasurableSet B := hB_cc.1
  obtain ⟨m_c, pts_comp, hinj_c, hmem_cD, hsep_c, hsep_cx, hcomp_cc, hr_le, hE_comp_le⟩ :=
    hbuild hcfg hz hUz hW1 hWR hδ
  have hcmp := hcmp_bd hcfg_half hz hUz hW1 hWR hinj_c hmem_cD hsep_c hsep_cx hcomp_cc
  let m_D : ℕ := (Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D)).card
  let r_c : ℝ := |((m_c : ℕ) : ℝ) - (m_D : ℝ)|
  have hrb_err : r_c * logFactor p ((d : ℝ) - s) W ≤ (2 * C_drop * C_log) * energyErr d a_exp W := by
    have hlog_nn : 0 ≤ logFactor p ((d : ℝ) - s) W := by
      unfold logFactor; split_ifs
      · linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * W by linarith)]
      · norm_num
    calc r_c * logFactor p ((d : ℝ) - s) W
        ≤ (2 * C_drop * W ^ ((d : ℝ) - 1)) * logFactor p ((d : ℝ) - s) W := mul_le_mul_of_nonneg_right hr_le hlog_nn
      _ = (2 * C_drop) * (W ^ ((d : ℝ) - 1) * logFactor p ((d : ℝ) - s) W) := by ring
      _ ≤ (2 * C_drop) * (C_log * energyErr d a_exp W) := mul_le_mul_of_nonneg_left (hlog_bd hW1) (by positivity)
      _ = (2 * C_drop * C_log) * energyErr d a_exp W := by ring
  have hr2_err : r_c ^ 2 * W ^ (((d : ℝ) - s) - (d : ℝ)) ≤ (4 * C_drop ^ 2) * energyErr d a_exp W := by
    have hsq : r_c ^ 2 ≤ (2 * C_drop * W ^ ((d : ℝ) - 1)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hr_le 2
    have hpow_le : (W ^ ((d : ℝ) - 1)) ^ 2 * W ^ (((d : ℝ) - s) - (d : ℝ)) ≤ W ^ ((d : ℝ) - 1) := by
      rw [← Real.rpow_natCast (W ^ ((d : ℝ) - 1)) 2, ← Real.rpow_mul hW_pos.le, ← Real.rpow_add hW_pos]
      exact Real.rpow_le_rpow_of_exponent_le hW1 (by push_cast; linarith)
    have hWd1_err : W ^ ((d : ℝ) - 1) ≤ energyErr d a_exp W := by
      unfold energyErr; exact le_mul_of_one_le_right (by positivity) (dyadicJ_ge_one a_exp W)
    calc r_c ^ 2 * W ^ (((d : ℝ) - s) - (d : ℝ))
        ≤ (2 * C_drop * W ^ ((d : ℝ) - 1)) ^ 2 * W ^ (((d : ℝ) - s) - (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (4 * C_drop ^ 2) * ((W ^ ((d : ℝ) - 1)) ^ 2 * W ^ (((d : ℝ) - s) - (d : ℝ))) := by ring
      _ ≤ (4 * C_drop ^ 2) * W ^ ((d : ℝ) - 1) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ (4 * C_drop ^ 2) * energyErr d a_exp W := mul_le_mul_of_nonneg_left hWd1_err (by positivity)
  have hK0_symm : ∀ a b : Amb d, ‖b - a‖ ^ (-s) = ‖a - b‖ ^ (-s) := fun a b => by rw [norm_sub_rev]
  have hK0_int : ∀ {E₁ E₂ : Set (Amb d)}, MeasurableSet E₁ → MeasurableSet E₂ →
      (∀ a : S d, Integrable (fun b : S d => E₂.indicator (fun y => ‖R • (a : Amb d) - y‖ ^ (-s)) (R • (b : Amb d))) (sigma d)) ∧
      (∀ b : S d, Integrable (fun a : S d => E₁.indicator (fun y => ‖y - R • (b : Amb d)‖ ^ (-s)) (R • (a : Amb d))) (sigma d)) ∧
      Integrable (fun p : S d × S d =>
        E₁.indicator (fun a => E₂.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) :=
    fun hE₁ hE₂ => integrable_riesz_prod_sigma (N := N) (K := fun a b : Amb d => ‖a - b‖ ^ (-s)) (M := 1)
      hd hcfg.hN hsd hE₁ hE₂
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s))
      zero_le_one (fun a b => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])
  have hE_x_split : localEnergy d N N x D s =
      localEnergy d N N x B s + localEnergy d N N x (D \ B) s +
      2 * ptsDoubleOn d N N N x x B (D \ B) (fun a b => ‖a - b‖ ^ (-s)) := by
    unfold localEnergy
    conv_lhs => rw [show D = B ∪ (D \ B) from (Set.union_sdiff_cancel hB_sub).symm]
    exact ptsDoubleOn_disjoint_union_symm (pts := x) hB_meas (hD_meas.diff hB_meas)
      disjoint_sdiff_self_right hK0_symm (fun hE₁ hE₂ _ _ => hK0_int hE₁ hE₂)
  have hcross_orig : |ptsDoubleOn d N N N x x B (D \ B) (fun a b => ‖a - b‖ ^ (-s))| ≤
      C_cross * (C_cut * (C_ball + C_cut) + 1) * energyErr d a_exp W := by
    have hcg : ptsDoubleOn d N N N x x B (D \ B) (fun a b => ‖a - b‖ ^ (-s)) =
        ptsDoubleOn d N N N x x B (D \ B)
          (fun a b => stressChi (‖a - b‖ / (2 : ℝ) ^ (dyadicN W)) * ‖a - b‖ ^ (-s)) := by
      refine ptsDoubleOn_congr (fun y₁ y₂ h1 h2 _ => ?_) hd
      have h4W : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 4 * W := by
        have htri := norm_add_le (R • (y₁ : Amb d) - R • z) (R • z - R • (y₂ : Amb d))
        rw [norm_sub_rev (R • z)] at htri; simp only [sub_add_sub_cancel] at htri
        linarith only [htri, hD_dist _ (hB_sub h1), hD_dist _ h2.1]
      rw [stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (h4W.trans (dyadicN_ge hW1))), one_mul]
    rw [hcg]
    exact hcross_bd hcfg.hN hz hUz hW1 hWR (fun _ => diagExpEquiv d hd δ)
      (fun _ => diagExpEquiv_det hd δ) (fun _ u => diagExpEquiv_bilip hd (hδ.trans (deformDelta0_spec hd).2.1) u)
      subset_rfl (fun y hy => hy.2)
      (fun i j hij _ _ => by linarith only [sep_rescaled hcfg hij, hc_sep])
      (fun i j hij _ _ _ _ => by linarith only [sep_rescaled hcfg hij, hc_sep])
      (fun i j hij _ _ _ => by
        have hne : i ≠ j := fun h => hij (congrArg x h)
        linarith only [sep_rescaled hcfg hne, hc_sep])
      hB_cc hDB_cc
  have htay := htay_bd hcfg hz hUz hW1 hWR hδ
  have hfv := (hfv_bd hcfg hz hUz hW1 hWR hδ).2
  have hErr_nn : 0 ≤ energyErr d a_exp W := by unfold energyErr; have := dyadicJ_ge_one a_exp W; positivity
  have hδ_fv : |δ * (ptsDoubleOn d N N N x x D D (deformK1 hd z U R s) -
        ptsDoubleOn d N N N x x B B (deformK1 hd z U R s))| ≤
      C_fv * δ ^ 2 * W ^ d + C_fv * energyErr d a_exp W := by
    rw [abs_mul]
    have hδ1 : |δ| ≤ 1 := (hδ.trans (deformDelta0_spec hd).2.1).trans (by norm_num)
    calc |δ| * |ptsDoubleOn d N N N x x D D (deformK1 hd z U R s) -
            ptsDoubleOn d N N N x x B B (deformK1 hd z U R s)|
        ≤ |δ| * (C_fv * (|δ| * W ^ d + energyErr d a_exp W)) := mul_le_mul_of_nonneg_left hfv (abs_nonneg δ)
      _ = C_fv * |δ| ^ 2 * W ^ d + |δ| * (C_fv * energyErr d a_exp W) := by ring
      _ ≤ C_fv * δ ^ 2 * W ^ d + 1 * (C_fv * energyErr d a_exp W) := by
          rw [sq_abs]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hC_fv.le hErr_nn))
      _ = C_fv * δ ^ 2 * W ^ d + C_fv * energyErr d a_exp W := by ring
  have hcmp_err : C_cmp * (C_Z + 1) * (energyErr d a_exp W + r_c * logFactor p ((d : ℝ) - s) W +
        r_c ^ 2 * W ^ (((d : ℝ) - s) - (d : ℝ))) ≤
      C_cmp * (C_Z + 1) * (1 + 2 * C_drop * C_log + 4 * C_drop ^ 2) * energyErr d a_exp W := by
    have hsum : energyErr d a_exp W + r_c * logFactor p ((d : ℝ) - s) W + r_c ^ 2 * W ^ (((d : ℝ) - s) - (d : ℝ)) ≤
        (1 + 2 * C_drop * C_log + 4 * C_drop ^ 2) * energyErr d a_exp W := by linarith only [hrb_err, hr2_err]
    calc _ ≤ C_cmp * (C_Z + 1) * ((1 + 2 * C_drop * C_log + 4 * C_drop ^ 2) * energyErr d a_exp W) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  dsimp only [C_quad, C_lin_err, C_err_comp]
  dsimp only [r_c, m_D] at hcmp_err
  linarith only [hcmp, hcmp_err, hE_comp_le, hE_x_split,
    (abs_le.mp hcross_orig).1, (abs_le.mp htay).2, (abs_le.mp hδ_fv).1]

/-- `(S7)` rank-two bound in the square-root form `W ^ d * (dyadicJ a W / W) ^ (1 / 2)`. -/
theorem rankTwo_deform_bound {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hp_hi : p < 1) (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_rk2 : ℝ, 0 < C_rk2 ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let D : Set (Amb d) := eaBall d z U R W
        let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
        |ptsDoubleOn d N N N x x D D (deformK1 hd z U R s)| ≤
          C_rk2 * W ^ d * (dyadicJ a_exp W / W) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C_quad, C_lin_err, hC_quad, hC_lin_err, hone⟩ :=
    rankTwo_deform_one_sided hd hs_gt hsd hp_lo hp_hi m_ord hm_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_fv, hC_fv, hfv_bd⟩ := deform_first_var_ball_and_sdiff_bound hd hs_gt hsd hp_lo hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  let C_rk2 : ℝ := max (C_quad + C_lin_err) (C_fv / deformDelta0 d hd)
  have hδ0_pos : 0 < deformDelta0 d hd := (deformDelta0_spec hd).1
  refine ⟨C_rk2, by positivity, fun {N x} hcfg {z} hz {U} hUz {W} hW1 hWR => ?_⟩
  intro R D a_exp
  have hW_pos : 0 < W := by linarith
  have hkey : ∀ δ : ℝ, |δ| ≤ deformDelta0 d hd →
      -(δ * ptsDoubleOn d N N N x x D D (deformK1 hd z U R s)) ≤
        C_quad * δ ^ 2 * W ^ d + C_lin_err * energyErr d a_exp W :=
    fun δ hδ => hone hcfg hz hUz hW1 hWR hδ
  -- Optimize `δ = ±t` with `t = (dyadicJ a_exp W / W)^(1/2)`
  let t : ℝ := (dyadicJ a_exp W / W) ^ ((1 : ℝ) / 2)
  have hJ_pos : 0 < dyadicJ a_exp W := lt_of_lt_of_le one_pos (dyadicJ_ge_one a_exp W)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hJ_pos hW_pos) _
  by_cases ht_le : t ≤ deformDelta0 d hd
  · have ht_abs : |t| ≤ deformDelta0 d hd := by rwa [abs_of_pos ht_pos]
    have ht_neg_abs : |-t| ≤ deformDelta0 d hd := by rwa [abs_neg, abs_of_pos ht_pos]
    have hpos_d := hkey t ht_abs
    have hneg_d := hkey (-t) ht_neg_abs
    have ht_sq : t ^ 2 = dyadicJ a_exp W / W := by
      dsimp only [t]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_pos hJ_pos hW_pos).le]; norm_num
    have hE_eq : energyErr d a_exp W = t ^ 2 * W ^ d := by
      rw [ht_sq]; unfold energyErr
      rw [← Real.rpow_natCast W d, div_mul_eq_mul_div, mul_comm (dyadicJ a_exp W),
        mul_div_right_comm, show W ^ (d : ℝ) / W = W ^ ((d : ℝ) - 1) by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hW_pos, ← sub_eq_add_neg]]
    have habs_t : t * |ptsDoubleOn d N N N x x D D (deformK1 hd z U R s)| ≤
        (C_quad + C_lin_err) * t ^ 2 * W ^ d := by
      rw [hE_eq] at hpos_d hneg_d
      rw [neg_sq] at hneg_d
      have h1 : t * ptsDoubleOn d N N N x x D D (deformK1 hd z U R s) ≤ (C_quad + C_lin_err) * t ^ 2 * W ^ d := by
        linarith
      have h2 : -(t * ptsDoubleOn d N N N x x D D (deformK1 hd z U R s)) ≤ (C_quad + C_lin_err) * t ^ 2 * W ^ d := by
        linarith
      have hmul_abs : t * |ptsDoubleOn d N N N x x D D (deformK1 hd z U R s)| =
          |t * ptsDoubleOn d N N N x x D D (deformK1 hd z U R s)| := by
        rw [abs_mul, abs_of_pos ht_pos]
      rw [hmul_abs]
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hdiv : |ptsDoubleOn d N N N x x D D (deformK1 hd z U R s)| ≤ (C_quad + C_lin_err) * W ^ d * t := by
      have hmul : t * |ptsDoubleOn d N N N x x D D (deformK1 hd z U R s)| ≤ t * ((C_quad + C_lin_err) * W ^ d * t) := by
        linarith [show t * ((C_quad + C_lin_err) * W ^ d * t) = (C_quad + C_lin_err) * t ^ 2 * W ^ d by ring]
      exact le_of_mul_le_mul_left hmul ht_pos
    exact hdiv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ht_pos.le)
  · push Not at ht_le
    have h0_abs : |(0 : ℝ)| ≤ deformDelta0 d hd := by rw [abs_zero]; exact hδ0_pos.le
    have hfull := (hfv_bd hcfg hz hUz hW1 hWR h0_abs).1
    have h1 : C_fv ≤ (C_fv / deformDelta0 d hd) * t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ0_pos]
      exact mul_le_mul_of_nonneg_left ht_le.le hC_fv.le
    calc |ptsDoubleOn d N N N x x D D (deformK1 hd z U R s)|
        ≤ C_fv * W ^ d := hfull
      _ ≤ ((C_fv / deformDelta0 d hd) * t) * W ^ d := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (C_fv / deformDelta0 d hd) * W ^ d * t := by ring
      _ ≤ C_rk2 * W ^ d * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) ht_pos.le

/-! ## Section 3: General Traceless Deformation Bound `(S7)` -/

/-- Orthogonal matrix `O : Matrix (Fin d) (Fin d) ℝ` induces a linear isometry equivalence on `Ed d`. -/
private noncomputable def edIsoOfOrthMat {d : ℕ} (O : Matrix (Fin d) (Fin d) ℝ)
    (hOtO : O.transpose * O = 1) (hOOt : O * O.transpose = 1) : Ed d ≃ₗᵢ[ℝ] Ed d :=
  let toFun : Ed d →ₗ[ℝ] Ed d :=
    { toFun := fun u => WithLp.toLp 2 (O.mulVec (WithLp.ofLp u))
      map_add' := fun u v => by ext i; change (O.mulVec (WithLp.ofLp u + WithLp.ofLp v)) i = _; rw [Matrix.mulVec_add]; rfl
      map_smul' := fun c u => by ext i; change (O.mulVec (c • WithLp.ofLp u)) i = _; rw [Matrix.mulVec_smul]; rfl }
  let invFun : Ed d →ₗ[ℝ] Ed d :=
    { toFun := fun u => WithLp.toLp 2 (O.transpose.mulVec (WithLp.ofLp u))
      map_add' := fun u v => by ext i; change (O.transpose.mulVec (WithLp.ofLp u + WithLp.ofLp v)) i = _; rw [Matrix.mulVec_add]; rfl
      map_smul' := fun c u => by ext i; change (O.transpose.mulVec (c • WithLp.ofLp u)) i = _; rw [Matrix.mulVec_smul]; rfl }
  let e : Ed d ≃ₗ[ℝ] Ed d := LinearEquiv.ofLinearMap toFun invFun
    (LinearMap.ext fun u => by ext i; change (O.mulVec (O.transpose.mulVec (WithLp.ofLp u))) i = (WithLp.ofLp u) i; rw [Matrix.mulVec_mulVec, hOOt, Matrix.one_mulVec])
    (LinearMap.ext fun u => by ext i; change (O.transpose.mulVec (O.mulVec (WithLp.ofLp u))) i = (WithLp.ofLp u) i; rw [Matrix.mulVec_mulVec, hOtO, Matrix.one_mulVec])
  { toLinearEquiv := e
    norm_map' := fun u => by
      have hsq : ‖e u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp_rw [Real.norm_eq_abs, sq_abs]
        have hdot : ∀ v : Fin d → ℝ, ∑ i : Fin d, (v i) ^ 2 = dotProduct v v := fun v => by
          simp [dotProduct, sq]
        change ∑ i : Fin d, (O.mulVec (WithLp.ofLp u) i) ^ 2 = ∑ i : Fin d, (u i) ^ 2
        rw [hdot, hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hOtO, Matrix.one_mulVec]
      nlinarith [norm_nonneg (e u), norm_nonneg u] }

/-- Decompose any symmetric-tangent traceless operator `M` at `z` into `d - 1` rotated rank-two
operators with bounded coefficients `|c k| ≤ d ^ 2 * ‖M‖`. -/
private lemma symm_traceless_clm_decomp {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    (M : Amb d →L[ℝ] Amb d) (hM_st : Part4bGeomOps.IsSymmTan 1 z M)
    (hM_tr : Part4bGeomOps.tensorTrace M = 0) :
    ∃ (c : Fin (d - 1) → ℝ) (Uk : Fin (d - 1) → (Ed d →ₗᵢ[ℝ] Amb d)),
      (∀ k u, ⟪Uk k u, z⟫_ℝ = 0) ∧
      M = ∑ k : Fin (d - 1), c k • rankTwoAmb d hd (Uk k) ∧
      ∀ k : Fin (d - 1), |c k| ≤ (d : ℝ) ^ 2 * ‖M‖ := by
  let e_ed : Fin d → Ed d := fun i => EuclideanSpace.single i 1
  let M_mat : Matrix (Fin d) (Fin d) ℝ := fun i j => ⟪U (e_ed i), M (U (e_ed j))⟫_ℝ
  have hM_symm : M_mat.transpose = M_mat := by
    ext i j; change ⟪U (e_ed j), M (U (e_ed i))⟫_ℝ = ⟪U (e_ed i), M (U (e_ed j))⟫_ℝ
    rw [real_inner_comm, hM_st.1]
  have hM_mat_tr : M_mat.trace = 0 := by
    have htr := Part4bGeomOps.tensorTrace_eq_sum_frame hz hUz M
    rw [hM_tr, hM_st.2, inner_zero_left, zero_add] at htr
    simp only [Matrix.trace, Matrix.diag, M_mat]
    calc ∑ i : Fin d, ⟪U (e_ed i), M (U (e_ed i))⟫_ℝ
        = ∑ i : Fin d, ⟪M (U (e_ed i)), U (e_ed i)⟫_ℝ := Finset.sum_congr rfl fun i _ => real_inner_comm _ _
      _ = 0 := htr.symm
  obtain ⟨c, O, hO_orth, hM_dec, hc_frob, _⟩ := Part4aEqualAreaAndDiv.symm_traceless_decomp d hd M_mat hM_symm hM_mat_tr
  let Q : Fin (d - 1) → (Ed d ≃ₗᵢ[ℝ] Ed d) := fun k => edIsoOfOrthMat (O k) (hO_orth k).1 (hO_orth k).2
  let Uk : Fin (d - 1) → (Ed d →ₗᵢ[ℝ] Amb d) := fun k => U.comp (Q k).toLinearIsometry
  have hUk_z : ∀ k u, ⟪Uk k u, z⟫_ℝ = 0 := fun k u => hUz (Q k u)
  refine ⟨c, Uk, hUk_z, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun y => ?_
    have hdecomp := Part4aEqualAreaAndDiv.orth_decomp_amb z hz U hUz y
    have hL_y : M y = M (U (ContinuousLinearMap.adjoint U.toContinuousLinearMap y)) := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, hM_st.2, smul_zero, zero_add]
    have hR_z : (∑ k : Fin (d - 1), c k • rankTwoAmb d hd (Uk k)) z = 0 := by
      rw [sum_apply]
      exact Finset.sum_eq_zero fun k _ => by
        rw [smul_apply]
        dsimp only [rankTwoAmb, ContinuousLinearMap.comp_apply]
        rw [Part4aEqualAreaAndDiv.adjoint_U_apply_z z (Uk k) (hUk_z k), map_zero, map_zero, smul_zero]
    have hR_y : (∑ k : Fin (d - 1), c k • rankTwoAmb d hd (Uk k)) y =
        (∑ k : Fin (d - 1), c k • rankTwoAmb d hd (Uk k)) (U (ContinuousLinearMap.adjoint U.toContinuousLinearMap y)) := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, hR_z, smul_zero, zero_add]
    rw [hL_y, hR_y]
    let u := ContinuousLinearMap.adjoint U.toContinuousLinearMap y
    have hu_exp : u = ∑ j : Fin d, u j • e_ed j := by
      ext i; simp [e_ed, Finset.sum_apply, Pi.single_apply]
    have h_basis : ∀ j : Fin d, M (U (e_ed j)) = (∑ k : Fin (d - 1), c k • rankTwoAmb d hd (Uk k)) (U (e_ed j)) := fun j => by
      have h1 : ∀ a b : Amb d, ⟪a, z⟫_ℝ = 0 → ⟪b, z⟫_ℝ = 0 →
          (∀ i : Fin d, ⟪U (e_ed i), a⟫_ℝ = ⟪U (e_ed i), b⟫_ℝ) → a = b := fun a b haz hbz hi => by
        have hda := Part4aEqualAreaAndDiv.orth_decomp_amb z hz U hUz a
        have hdb := Part4aEqualAreaAndDiv.orth_decomp_amb z hz U hUz b
        rw [haz, zero_smul, zero_add] at hda; rw [hbz, zero_smul, zero_add] at hdb
        rw [hda, hdb]; congr 1; ext i
        have hcoord : ∀ w : Amb d, (ContinuousLinearMap.adjoint U.toContinuousLinearMap w) i = ⟪U (e_ed i), w⟫_ℝ := fun w => by
          have h1' : (ContinuousLinearMap.adjoint U.toContinuousLinearMap w) i =
              ⟪e_ed i, ContinuousLinearMap.adjoint U.toContinuousLinearMap w⟫_ℝ := by
            rw [real_inner_comm]; simp [e_ed, EuclideanSpace.inner_single_right]
          rw [h1', ContinuousLinearMap.adjoint_inner_right]; rfl
        rw [hcoord a, hcoord b, hi i]
      refine h1 _ _ ?_ ?_ fun i => ?_
      · rw [hM_st.1, hM_st.2, inner_zero_right]
      · simp only [sum_apply, smul_apply, sum_inner, real_inner_smul_left]
        exact Finset.sum_eq_zero fun k _ => by
          have hzk : ⟪rankTwoAmb d hd (Uk k) (U (e_ed j)), z⟫_ℝ = 0 := hUk_z k _
          rw [hzk, mul_zero]
      · have hmat_ij : ⟪U (e_ed i), M (U (e_ed j))⟫_ℝ =
            ∑ k : Fin (d - 1), c k * (O k * Part4aEqualAreaAndDiv.rankTwoDiag d hd * (O k).transpose) i j := by
          have := congr_fun (congr_fun hM_dec i) j
          simpa [M_mat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this
        rw [hmat_ij]
        simp only [sum_apply, smul_apply, inner_sum, real_inner_smul_right]
        refine Finset.sum_congr rfl fun k _ => congrArg (c k * ·) ?_
        dsimp only [rankTwoAmb, ContinuousLinearMap.comp_apply]
        have hadj_U : ContinuousLinearMap.adjoint (Uk k).toContinuousLinearMap (U (e_ed j)) = (Q k).symm (e_ed j) := by
          apply (Uk k).injective
          have hdec := Part4aEqualAreaAndDiv.orth_decomp_amb z hz (Uk k) (hUk_z k) (U (e_ed j))
          rw [hUz (e_ed j), zero_smul, zero_add] at hdec
          rw [← hdec]; change U (e_ed j) = U (Q k ((Q k).symm (e_ed j))); simp
        rw [hadj_U]
        change (O k * Part4aEqualAreaAndDiv.rankTwoDiag d hd * (O k).transpose) i j =
          ⟪U (e_ed i), U (Q k (rankTwoCLM d hd ((Q k).symm (e_ed j))))⟫_ℝ
        rw [U.inner_map_map]
        have hQ_inner : ⟪e_ed i, Q k (rankTwoCLM d hd ((Q k).symm (e_ed j)))⟫_ℝ =
            (Q k (rankTwoCLM d hd ((Q k).symm (e_ed j)))) i := by
          rw [real_inner_comm]; simp [e_ed, EuclideanSpace.inner_single_right]
        rw [hQ_inner]
        have hQsymm_j : ∀ l : Fin d, ((Q k).symm (e_ed j)) l = O k j l := fun l => by
          change ((O k).transpose.mulVec (WithLp.ofLp (e_ed j))) l = O k j l
          simp [Matrix.mulVec, dotProduct, e_ed, Matrix.transpose_apply]
        have hdiag_l : ∀ l : Fin d, (rankTwoCLM d hd ((Q k).symm (e_ed j))) l =
            (Part4aEqualAreaAndDiv.rankTwoDiag d hd * (O k).transpose) l j := fun l => by
          rw [rankTwoCLM_apply, hQsymm_j l]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Part4aEqualAreaAndDiv.rankTwoDiag]
          by_cases h0 : l = ⟨0, by omega⟩
          · subst h0; simp only [ite_true]
            rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d) (fun m _ hm => by simp [hm]) (fun h => absurd (Finset.mem_univ _) h)]
            simp
          · by_cases h1' : l = ⟨1, by omega⟩
            · subst h1'; simp only [h0, ite_false, ite_true]
              have hne01 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
              rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin d) (fun m _ hm => by simp [hne01, hm]) (fun h => absurd (Finset.mem_univ _) h)]
              simp [hne01]
            · simp only [h0, h1', ite_false]
              exact (Finset.sum_eq_zero fun m _ => by simp [h0, h1']).symm
        rw [Matrix.mul_assoc]
        change (O k * (Part4aEqualAreaAndDiv.rankTwoDiag d hd * (O k).transpose)) i j =
          (O k).mulVec (WithLp.ofLp (rankTwoCLM d hd ((Q k).symm (e_ed j)))) i
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun l _ => congrArg (O k i l * ·) (hdiag_l l).symm
    change M (U u) = (∑ k : Fin (d - 1), c k • rankTwoAmb d hd (Uk k)) (U u)
    rw [hu_exp, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, map_smul, h_basis j]
  · intro k
    have hmat_entry : ∀ i j : Fin d, (M_mat i j) ^ 2 ≤ ‖M‖ ^ 2 := fun i j => by
      have habs : |M_mat i j| ≤ ‖M‖ := by
        dsimp only [M_mat]
        have he1 : ∀ l : Fin d, ‖U (e_ed l)‖ = 1 := fun l => by rw [U.norm_map]; simp [e_ed]
        exact (abs_real_inner_le_norm _ _).trans (by rw [he1 i, one_mul]; exact (M.le_opNorm _).trans (by rw [he1 j, mul_one]))
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum_sq : ∑ i : Fin d, ∑ j : Fin d, (M_mat i j) ^ 2 ≤ ((d : ℝ) * ‖M‖) ^ 2 := by
      calc ∑ i : Fin d, ∑ j : Fin d, (M_mat i j) ^ 2
          ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖M‖ ^ 2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hmat_entry i j
        _ = ((d : ℝ) * ‖M‖) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hsqrt : Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M_mat i j) ^ 2) ≤ (d : ℝ) * ‖M‖ := by
      calc Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M_mat i j) ^ 2)
          ≤ Real.sqrt (((d : ℝ) * ‖M‖) ^ 2) := Real.sqrt_le_sqrt hsum_sq
        _ = (d : ℝ) * ‖M‖ := Real.sqrt_sq (by positivity)
    exact (hc_frob k).trans ((mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg d)).trans_eq (by ring))

/-- Master `(S7)` traceless equal-area deformation first-variation bound. -/
theorem traceless_deform_bound {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2))
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_tr : ℝ, 0 < C_tr ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (M : Amb d →L[ℝ] Amb d),
        Part4bGeomOps.IsSymmTan 1 z M →
        Part4bGeomOps.tensorTrace M = 0 →
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let D : Set (Amb d) := eaBall d z U R W
        let vM : Amb d → Amb d := Part4bGeomOps.eaDeformVec d z U R M
        |ptsDoubleOn d N N N x x D D (fun a b => -s * ‖a - b‖ ^ (-s - 2) * ⟪vM a - vM b, a - b⟫_ℝ)| ≤
          C_tr * ‖M‖ * W ^ ((d : ℝ) - γ) := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨C_ball, _, hball_cc⟩ := clipped_count_eaBall hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_rk2, hC_rk2, hrk2⟩ := rankTwo_deform_bound hd hs_gt hsd hp_lo hp_hi m_ord hm_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_gam, hC_gam, hgam⟩ := energyErr_and_logFactor_le_rpow_gamma hsd hp_lo hγ_pos hγ_hi
  obtain ⟨C_ker, hC_ker, hker⟩ := deform_kernels_shell_bounds hd hs_pos 0
  let C_tr : ℝ := ((d - 1 : ℕ) : ℝ) * ((d : ℝ) ^ 2) * C_rk2 * C_gam + 1
  refine ⟨C_tr, by positivity, fun {N x} hcfg {z} hz {U} hUz {W} hW1 hWR M hM_st hM_tr => ?_⟩
  intro R D vM
  have hR : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hWR' : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R := hWR
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith [hWR', hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
  have hD_meas : MeasurableSet D := (hball_cc hcfg hz hUz hW1 hWR).1
  have hD_dist : ∀ y ∈ D, ‖y - R • z‖ ≤ 2 * W := fun y hy => eaBall_dist_le hd hz hUz hR hW_lt_cea.le hy
  obtain ⟨c, Uk, hUk_z, hM_eq_sum, hc_bd⟩ := symm_traceless_clm_decomp hd hz hUz M hM_st hM_tr
  -- Linearity + frame-independence of `vM` and `eaBall`
  let K_M : Amb d → Amb d → ℝ := fun a b => -s * ‖a - b‖ ^ (-s - 2) * ⟪vM a - vM b, a - b⟫_ℝ
  have hK_eq_sum : ∀ a ∈ D, ∀ b ∈ D,
      K_M a b = ∑ k : Fin (d - 1), c k * deformK1 hd z (Uk k) R s a b := fun a ha b hb => by
    have hv_sum : ∀ y ∈ D, vM y = ∑ k : Fin (d - 1), c k • Part4bGeomOps.eaDeformVec d z (Uk k) R (rankTwoAmb d hd (Uk k)) y := fun y hy => by
      have hy_lt : ‖y - R • z‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by
        nlinarith [hD_dist y hy, hWR', Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
      have hlin : ∀ (S_f : Finset (Fin (d - 1))),
          Part4bGeomOps.eaDeformVec d z U R (∑ k ∈ S_f, c k • rankTwoAmb d hd (Uk k)) y =
          ∑ k ∈ S_f, c k • Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd (Uk k)) y := fun S_f => by
        induction S_f using Finset.induction_on with
        | empty => simp [Part4bGeomOps.eaDeformVec]
        | insert k S' hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, (Part4bGeomOps.eaDeformVec_linear_M z U R y).1,
            (Part4bGeomOps.eaDeformVec_linear_M z U R y).2, ih]
      change Part4bGeomOps.eaDeformVec d z U R M y = _
      rw [hM_eq_sum, hlin Finset.univ]
      refine Finset.sum_congr rfl fun k _ => congrArg (c k • ·) ?_
      exact Part4bGeomOps.eaDeformVec_frame_indep hd hz hUz (hUk_z k) hR (rankTwoAmb d hd (Uk k)) hy_lt
    dsimp only [K_M, deformK1]
    rw [hv_sum a ha, hv_sum b hb, ← Finset.sum_sub_distrib, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← smul_sub, real_inner_smul_left]; ring
  -- Integrability of each `deformK1` term on `D × D`
  let Kk_D : Fin (d - 1) → Amb d → Amb d → ℝ := fun k a b =>
    if a ∈ D ∧ b ∈ D then deformK1 hd z (Uk k) R s a b else 0
  have hK1_D_int : ∀ k : Fin (d - 1),
      (∀ a : S d, Integrable (fun b : S d => D.indicator (Kk_D k (R • (a : Amb d))) (R • (b : Amb d))) (sigma d)) ∧
      (∀ b : S d, Integrable (fun a : S d => D.indicator (fun y => Kk_D k y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) ∧
      Integrable (fun p : S d × S d =>
        D.indicator (fun a => D.indicator (Kk_D k a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) := fun k => by
    have hKk_m : Measurable (Function.uncurry (Kk_D k)) := by
      have hv_m : Measurable (fun a : Amb d => if a ∈ D then Part4bGeomOps.eaDeformVec d z (Uk k) R (rankTwoAmb d hd (Uk k)) a else 0) := by
        have hcd_v := Part4bGeomOps.eaDeformVec_contDiffOn hd hz (hUk_z k) hR (rankTwoAmb d hd (Uk k))
        have hsub_o : D ⊆ Metric.ball (R • z) (Part4aEqualAreaAndDiv.c_ea' d * R) := fun y hy => by
          rw [Metric.mem_ball, dist_eq_norm]; nlinarith [hD_dist y hy, hWR', Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
        have hmeas_v : Measurable (Set.indicator D (Part4bGeomOps.eaDeformVec d z (Uk k) R (rankTwoAmb d hd (Uk k)))) :=
          measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball hD_meas hsub_o hcd_v.continuousOn
        have hfeq : (fun a : Amb d => if a ∈ D then Part4bGeomOps.eaDeformVec d z (Uk k) R (rankTwoAmb d hd (Uk k)) a else 0) =
            Set.indicator D (Part4bGeomOps.eaDeformVec d z (Uk k) R (rankTwoAmb d hd (Uk k))) := by
          ext a; by_cases ha : a ∈ D <;> simp [ha]
        rw [hfeq]; exact hmeas_v
      have heq : Function.uncurry (Kk_D k) = fun q : Amb d × Amb d => if q ∈ D ×ˢ D then
          -s * ‖q.1 - q.2‖ ^ (-s - 2) *
            ⟪(if q.1 ∈ D then Part4bGeomOps.eaDeformVec d z (Uk k) R (rankTwoAmb d hd (Uk k)) q.1 else 0) -
              (if q.2 ∈ D then Part4bGeomOps.eaDeformVec d z (Uk k) R (rankTwoAmb d hd (Uk k)) q.2 else 0),
              q.1 - q.2⟫_ℝ else 0 := by
        ext ⟨a, b⟩; by_cases h : a ∈ D ∧ b ∈ D <;> simp [Kk_D, deformK1, h]
      rw [heq]
      refine Measurable.ite (hD_meas.prod hD_meas) ?_ measurable_const
      exact (measurable_const.mul ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s - 2))).mul
        (((hv_m.comp measurable_fst).sub (hv_m.comp measurable_snd)).inner (continuous_fst.sub continuous_snd).measurable)
    exact integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hD_meas hD_meas (M := C_ker) hKk_m (by linarith [hC_ker]) fun a b => by
      dsimp only [Kk_D]; split_ifs with h
      · by_cases hab : a = b
        · subst hab; simp [deformK1]; positivity
        · exact (hker hz (hUk_z k) hR hW1 hWR (show |(0 : ℝ)| ≤ deformDelta0 d hd by rw [abs_zero]; exact (deformDelta0_spec hd).1.le)
            le_rfl (by linarith)).2.2.1 a b (by linarith [hD_dist a h.1]) (by linarith [hD_dist b h.2]) hab |>.2
      · rw [abs_zero]; positivity
  -- Expand `ptsDoubleOn D D K_M = ∑ k, c k * ptsDoubleOn D D (deformK1 Uk)`
  have hdbl_sum : ∀ S_f : Finset (Fin (d - 1)),
      ptsDoubleOn d N N N x x D D (fun a b => ∑ k ∈ S_f, c k * Kk_D k a b) =
        ∑ k ∈ S_f, c k * ptsDoubleOn d N N N x x D D (Kk_D k) := fun S_f => by
    induction S_f using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      unfold ptsDoubleOn; simp
    | insert k S' hk ih =>
      simp_rw [Finset.sum_insert hk]
      have hint_term : ∀ j : Fin (d - 1),
          (∀ a : S d, Integrable (fun b : S d => D.indicator (fun y => c j * Kk_D j (R • (a : Amb d)) y) (R • (b : Amb d))) (sigma d)) ∧
          (∀ b : S d, Integrable (fun a : S d => D.indicator (fun y => c j * Kk_D j y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) ∧
          Integrable (fun q : S d × S d =>
            D.indicator (fun a => D.indicator (fun b => c j * Kk_D j a b) (R • (q.2 : Amb d))) (R • (q.1 : Amb d))) ((sigma d).prod (sigma d)) := fun j =>
        ⟨fun a => ((hK1_D_int j).1 a).const_mul (c j) |>.congr (Eventually.of_forall fun b => by
            dsimp only; by_cases hb : R • (b : Amb d) ∈ D <;> simp [hb]),
         fun b => ((hK1_D_int j).2.1 b).const_mul (c j) |>.congr (Eventually.of_forall fun a => by
            dsimp only; by_cases ha : R • (a : Amb d) ∈ D <;> simp [ha]),
         ((hK1_D_int j).2.2.const_mul (c j)).congr (Eventually.of_forall fun q => by
            dsimp only; by_cases h1 : R • (q.1 : Amb d) ∈ D
            · by_cases h2 : R • (q.2 : Amb d) ∈ D <;> simp [h1, h2]
            · simp [h1])⟩
      have hint_S' :
          (∀ a : S d, Integrable (fun b : S d => D.indicator (fun y => ∑ j ∈ S', c j * Kk_D j (R • (a : Amb d)) y) (R • (b : Amb d))) (sigma d)) ∧
          (∀ b : S d, Integrable (fun a : S d => D.indicator (fun y => ∑ j ∈ S', c j * Kk_D j y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) ∧
          Integrable (fun q : S d × S d =>
            D.indicator (fun a => D.indicator (fun b => ∑ j ∈ S', c j * Kk_D j a b) (R • (q.2 : Amb d))) (R • (q.1 : Amb d))) ((sigma d).prod (sigma d)) := by
        refine ⟨fun a => (integrable_finsetSum S' fun j _ => (hint_term j).1 a).congr (Eventually.of_forall fun b => by
            dsimp only; by_cases hb : R • (b : Amb d) ∈ D <;> simp [hb]),
          fun b => (integrable_finsetSum S' fun j _ => (hint_term j).2.1 b).congr (Eventually.of_forall fun a => by
            dsimp only; by_cases ha : R • (a : Amb d) ∈ D <;> simp [ha]),
          (integrable_finsetSum S' fun j _ => (hint_term j).2.2).congr (Eventually.of_forall fun q => by
            dsimp only; by_cases h1 : R • (q.1 : Amb d) ∈ D
            · by_cases h2 : R • (q.2 : Amb d) ∈ D <;> simp [h1, h2]
            · simp [h1])⟩
      rw [ptsDoubleOn_add (K₁ := fun a b => c k * Kk_D k a b) (K₂ := fun a b => ∑ j ∈ S', c j * Kk_D j a b)
        (fun i => (hint_term k).1 (x i)) (fun i => hint_S'.1 (x i))
        (fun j => (hint_term k).2.1 (x j)) (fun j => hint_S'.2.1 (x j)) (hint_term k).2.2 hint_S'.2.2,
        ptsDoubleOn_smul (c k) (Kk_D k), ih]
  have hdbl_M : ptsDoubleOn d N N N x x D D K_M =
      ∑ k : Fin (d - 1), c k * ptsDoubleOn d N N N x x (eaBall d z (Uk k) R W) (eaBall d z (Uk k) R W) (deformK1 hd z (Uk k) R s) := by
    have hcg : ptsDoubleOn d N N N x x D D K_M =
        ptsDoubleOn d N N N x x D D (fun a b => ∑ k : Fin (d - 1), c k * Kk_D k a b) :=
      ptsDoubleOn_congr (fun y₁ y₂ h1 h2 _ => by
        rw [hK_eq_sum _ h1 _ h2]
        exact Finset.sum_congr rfl fun k _ => by dsimp only [Kk_D]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]) hd
    rw [hcg, hdbl_sum Finset.univ]
    refine Finset.sum_congr rfl fun k _ => congrArg (c k * ·) ?_
    have hDk : D = eaBall d z (Uk k) R W :=
      Part4bGeomOps.eaBall_frame_indep d hd hz hUz (hUk_z k) hR hW_pos.le hW_lt_cea
    rw [← hDk]
    exact ptsDoubleOn_congr (fun y₁ y₂ h1 h2 _ => by dsimp only [Kk_D]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]) hd
  have hgam_W := (hgam hW1).1
  have hW_pow : W ^ d * W ^ (-γ) = W ^ ((d : ℝ) - γ) := by
    rw [← Real.rpow_natCast W d, ← Real.rpow_add hW_pos, sub_eq_add_neg]
  rw [hdbl_M]
  calc |∑ k : Fin (d - 1), c k * ptsDoubleOn d N N N x x (eaBall d z (Uk k) R W) (eaBall d z (Uk k) R W) (deformK1 hd z (Uk k) R s)|
      ≤ ∑ k : Fin (d - 1), |c k| * |ptsDoubleOn d N N N x x (eaBall d z (Uk k) R W) (eaBall d z (Uk k) R W) (deformK1 hd z (Uk k) R s)| := by
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ => abs_mul _ _)
    _ ≤ ∑ _k : Fin (d - 1), ((d : ℝ) ^ 2 * ‖M‖) * (C_rk2 * W ^ d * (C_gam * W ^ (-γ))) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul (hc_bd k) ?_ (abs_nonneg _) (by positivity)
        exact (hrk2 hcfg hz (hUk_z k) hW1 hWR).trans (mul_le_mul_of_nonneg_left hgam_W (by positivity))
    _ = (((d - 1 : ℕ) : ℝ) * ((d : ℝ) ^ 2) * C_rk2 * C_gam) * ‖M‖ * (W ^ d * W ^ (-γ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ = (((d - 1 : ℕ) : ℝ) * ((d : ℝ) ^ 2) * C_rk2 * C_gam) * ‖M‖ * W ^ ((d : ℝ) - γ) := by rw [hW_pow]
    _ ≤ C_tr * ‖M‖ * W ^ ((d : ℝ) - γ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C_tr]; linarith) (norm_nonneg M)) (by positivity)

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless
