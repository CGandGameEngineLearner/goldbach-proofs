import Conjectures.EdgePublic.TothConditionalHistoryPath.InitialCycles
import Conjectures.EdgePublic.TothConditionalHistoryPath.InitialMass
import Conjectures.EdgePublic.TothConditionalHistoryPath.InitialArc
namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Finset Equiv SymSplitMergeArcs

private lemma descEmb {α β : Type} {S : Finset α} {U : Finset β}
    {x : α → ℝ} {y : β → ℝ} (hx : ∀ a ∈ S, 0 ≤ x a) (hy : ∀ b ∈ U, 0 ≤ y b)
    (f : α → β) (hf : Function.Injective f) (hm : ∀ a ∈ S, f a ∈ U)
    {u : ℝ} (hu : 0 ≤ u) (he : ∀ a ∈ S, x a ≤ u * y (f a)) (i : ℕ) :
    descRank (S.val.map x) i ≤ u * descRank (U.val.map y) i := by
  have hS : ∀ a ∈ S.val.map x, 0 ≤ a := fun a ha => by
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ha
    exact hx z hz
  have hU : ∀ b ∈ U.val.map y, 0 ≤ b := fun b hb => by
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hb
    exact hy z hz
  let t := descRank (U.val.map y) i
  have ht : 0 ≤ t := descRank_nonneg hU i
  by_contra! h
  have hi := (descRank_gt_iff hS (mul_nonneg hu ht) i).mp h
  apply lt_irrefl t
  apply (descRank_gt_iff hU ht i).mpr
  refine lt_of_lt_of_le hi ?_
  simp only [Multiset.filter_map,Multiset.card_map]
  change (S.filter (fun a => u * t < x a)).card ≤ (U.filter (fun b => t < y b)).card
  refine card_le_card_of_injOn f ?_ hf.injOn
  intro a ha
  obtain ⟨ha,hx⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨hm a ha, ?_⟩
  by_contra! h'
  exact hx.not_ge ((he a ha).trans (mul_le_mul_of_nonneg_left h' hu))

private lemma distUnder {k : ℕ} (π : Perm (Fin k)) (hk : 1 ≤ k)
    (x : ℕ → ℝ) (w : Fin k → ℝ) (u : ℝ)
    (q : Finset (Fin k) → ℝ)
    (hq : ∀ C ∈ cyclesOf π, q C = min (∑ j ∈ C, w j) (u * ((C.card:ℝ)/k)))
    (h₁ : ∀ i, descRank ((cyclesOf π).val.map q) i ≤ x i)
    (h₂ : ∀ i, descRank ((cyclesOf π).val.map q) i ≤ u * ranksK k π i) :
    distK k u x π ≤
      (∑ i ∈ range k, x i) - u + 2 * |(∑ j, w j) - u| +
        ∑ C ∈ cyclesOf π, |(∑ i ∈ C, w i) - (∑ i, w i) * ((C.card:ℝ) / k)| := by
  have hcard : (cyclesOf π).card ≤ k :=
    card_image_le.trans (by simp)
  let L (C : Finset (Fin k)) := (C.card:ℝ)/k
  let A (C : Finset (Fin k)) := ∑ j ∈ C, w j
  let W := ∑ j, w j
  have hl : ∑ C ∈ cyclesOf π, L C = 1 := by
    have h := sum_cyclesOf_biUnion π (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ,Fintype.card_fin] at h
    unfold L
    rw [← sum_div,h, div_self (ne_of_gt (Nat.cast_pos.mpr hk))]
  have hr : ∑ i ∈ range k, ranksK k π i = 1 := by
    simp_rw [ranksK_eq_descRank_cyclesOf hk]
    refine (descSumLong _ ?_).trans hl
    rw [Multiset.card_map]; exact hcard
  have hs : ∑ i ∈ range k, descRank ((cyclesOf π).val.map q) i = ∑ C ∈ cyclesOf π,q C :=
    descSumLong _ (by rw [Multiset.card_map]; exact hcard)
  have ha : ∑ C ∈ cyclesOf π, A C = W := sum_cyclesOf_biUnion π w
  have hd : ∑ C ∈ cyclesOf π, (A C + u*L C - 2*q C) ≤
      ∑ C ∈ cyclesOf π, (|A C-W*L C| + |W-u| * L C) := by
    refine sum_le_sum fun C hC => ?_
    rw [hq C hC]
    change A C + u * L C - 2 * min (A C) (u * L C) ≤ _
    have hab : A C + u * L C - 2 * min (A C) (u * L C) = |A C-u*L C| := by
      rcases le_total (A C) (u*L C) with h|h
      · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
      rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring
    rw [hab]
    have hh := abs_sub_le (A C) (W*L C) (u*L C)
    rw [← sub_mul,abs_mul, abs_of_nonneg (show 0 ≤ L C by unfold L;positivity)] at hh
    exact hh
  have hb : distK k u x π ≤ ∑ i ∈ range k, (x i + u * ranksK k π i -
      2 * descRank ((cyclesOf π).val.map q) i) := by
    refine sum_le_sum fun i _ => ?_
    rw [abs_le]
    constructor <;> linarith [h₁ i,h₂ i]
  rw [sum_sub_distrib,sum_add_distrib, ← mul_sum, ← mul_sum,hr,hs] at hb
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,hl,ha] at hd
  change _ ≤ (∑ i ∈ range k, x i) - u + 2 * |W-u| +
    ∑ C ∈ cyclesOf π, |A C-W*L C|
  linarith [neg_le_abs (W-u)]

private theorem distanceAt {d l k : ℕ} (hk : 1 ≤ k) (u : ℝ) (hu : 0 ≤ u)
    (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (τ : Equiv.Perm (Fin k)) :
    distK k u (ranks d l (σ * liftPerm T hT τ)) (segPerm σ T hT * τ) ≤
      topK k (σ * liftPerm T hT τ) - u + 2 * |cutMass σ T hT - u| +
      ∑ C ∈ cyclesOf (segPerm σ T hT * τ), |(∑ i ∈ C, segWeight σ T hT i) -
        cutMass σ T hT * ((C.card:ℝ) / k)| := by
  let ρ := σ * liftPerm T hT τ
  let π := segPerm σ T hT * τ
  let q (C : Finset (Fin k)) :=
    min (∑ j ∈ C, segWeight σ T hT j) (u * ((C.card:ℝ)/k))
  have hq (C) (_ : C ∈ cyclesOf π) : 0 ≤ q C := by
    unfold q segWeight
    exact le_min (sum_nonneg fun _ _ => by positivity) (by positivity)
  refine distUnder π hk (ranks d l ρ) (segWeight σ T hT) u q (fun _ _ => rfl) ?_ ?_
  · intro i
    rw [ranksReal]
    have h1 := descEmb (S:=cyclesOf π) (U:=cyclesOfX ρ)
      (y := fun C => (C.card:ℝ) / V d l) hq (fun _ _ => by positivity)
      (arcImg σ T hT) (arcImg_injective σ T hT) (arcImg_mem σ T hT τ)
      (u:=1) zero_le_one (fun C _ => by rw [one_mul,arcImg_mass];exact min_le_left _ _) i
    rw [one_mul] at h1
    exact h1
  · intro i
    rw [ranksK_eq_descRank_cyclesOf hk]
    exact descEmb (S:=cyclesOf π) (U:=cyclesOf π) (y := fun C => (C.card:ℝ) / k)
      hq (fun _ _ => by positivity) id Function.injective_id (fun _ h => h)
      hu (fun _ _ => min_le_right _ _) i

theorem initialDistance {d l k : ℕ} (hk : 1 ≤ k) (u : ℝ) (hu : 0 ≤ u)
    (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) :
    unifK k (fun τ =>
      distK k u (ranks d l (σ * liftPerm T hT τ)) (segPerm σ T hT * τ)) ≤
    unifK k (fun τ => topK k (σ * liftPerm T hT τ)) - u +
      2 * |cutMass σ T hT - u| +
      2 * Real.sqrt (∑ i, (segWeight σ T hT i)^2) := by
  have h := unifK_mono (distanceAt hk u hu σ T hT)
  rw [unifK_add, unifK_add, unifK_sub, unifK_const, unifK_const] at h
  refine h.trans (add_le_add le_rfl ?_)
  let F (π : Perm (Fin k)) := ∑ C ∈ cyclesOf π, |(∑ i ∈ C, segWeight σ T hT i) -
    cutMass σ T hT * ((C.card:ℝ) / k)|
  exact le_trans (unifK_mul_left k (segPerm σ T hT) F).le (initialCycles hk (segWeight σ T hT))

end
end Path765
