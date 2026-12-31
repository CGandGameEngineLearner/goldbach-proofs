import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsBase

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l n i j : ℕ} {β : ℝ}

def rot (β s t : ℝ) : ℝ := if s < t then t - s else t + β - s

lemma rot_meas (β s : ℝ) : Measurable (rot β s) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.sub_const s) ((measurable_id.add_const β).sub_const s)

variable {s r t : ℝ}

lemma rot_mem (hs : 0 ≤ s) (hs' : s ≤ β) (ht : t ∈ Set.Ioc 0 β) :
    rot β s t ∈ Set.Ioc 0 β := by
  obtain ⟨ht,ht'⟩ := ht
  simp only [Set.mem_Ioc, rot]
  split <;> constructor <;> linarith

lemma rot_inv (_hs : 0 ≤ s) (_hs' : s ≤ β) (ht : t ∈ Set.Ioc 0 β) :
    rot β (β-s) (rot β s t) = t := by
  obtain ⟨ht,ht'⟩ := ht
  unfold rot
  split_ifs <;> linarith

lemma rot_pre (hs : 0 ≤ s) (hs' : s + r ≤ β) (hr : 0 < r) (ht : t ∈ Set.Ioc 0 β) :
    rot β s t ∈ Set.Ioc 0 r ↔ t ∈ Set.Ioc s (s+r) := by
  have hm := (rot_mem hs (by linarith : s ≤ β) ht).1
  rw [Set.mem_Ioc, Set.mem_Ioc, and_iff_right hm]
  have ht0 := ht.1
  unfold rot
  split
  · constructor <;> intro h
    · exact ⟨by assumption,by linarith⟩
    · linarith [h.2]
  · constructor <;> intro h
    · exfalso; linarith
    · exact False.elim (by linarith [h.1])

lemma rot_vol (hs : 0 ≤ s) (hs' : s ≤ β) {A : Set ℝ} (hA : MeasurableSet A)
    (hA' : A ⊆ Set.Ioc 0 β) :
    volume.real (Set.Ioc 0 β ∩ rot β s ⁻¹' A) = volume.real A := by
  let B := A ∩ Set.Iic (β-s)
  let C := A ∩ Set.Ioi (β-s)
  let D := (fun x : ℝ => x + (-s)) ⁻¹' B
  let F := (fun x : ℝ => x + (β-s)) ⁻¹' C
  have hc : MeasurableSet C := hA.inter measurableSet_Ioi
  have hF : MeasurableSet F := hc.preimage (measurable_id.add_const _)
  have hD (x) (h : x ∈ D) : s < x ∧ x ≤ β := by
    have h₁ := (hA' h.1).1
    have h₂ : x + (-s) ≤ β - s := h.2
    exact ⟨by linarith,by linarith⟩
  have hF' (x) (h : x ∈ F) : 0 < x ∧ x ≤ s := by
    have h₁ := (hA' h.1).2
    have h₂ : β - s < x + (β - s) := h.2
    exact ⟨by linarith,by linarith⟩
  have he : Set.Ioc 0 β ∩ rot β s ⁻¹' A = D ∪ F := by
    ext x
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      change rot β s x ∈ A at h3
      unfold rot at h3
      split at h3
      · exact Or.inl ⟨by simpa only [sub_eq_add_neg] using h3,
          show x + (-s) ≤ β-s by linarith⟩
      · exact Or.inr ⟨by simpa only [sub_eq_add_neg, add_assoc] using h3,
          show β-s < x + (β-s) by linarith⟩
    · rintro (h|h)
      · have h1 := hD _ h
        refine ⟨⟨by linarith [h1.1],h1.2⟩, ?_⟩
        change rot β s x ∈ A
        simpa only [rot, h1.1, ↓reduceIte, sub_eq_add_neg] using
          (show x + (-s) ∈ A from h.1)
      · have h1 := hF' _ h
        refine ⟨⟨h1.1, h1.2.trans hs'⟩,?_⟩
        change rot β s x ∈ A
        simpa only [rot, not_lt.mpr h1.2, ↓reduceIte, sub_eq_add_neg, add_assoc] using
          (show x + (β-s) ∈ A from h.1)
  have hd : Disjoint D F :=
    Set.disjoint_left.mpr fun x hx hy => (not_lt.mpr (hF' x hy).2) (hD x hx).1
  have hbc : Disjoint B C := Set.disjoint_left.mpr fun x hx hy => (not_lt.mpr (show x ≤ β - s from hx.2)) hy.2
  have hAeq : B ∪ C = A := by
    unfold B C
    rw [← Set.inter_union_distrib_left, Set.Iic_union_Ioi, Set.inter_univ]
  unfold Measure.real
  rw [he, measure_union hd hF]
  change (volume ((fun x : ℝ => x + (-s)) ⁻¹' B) +
    volume ((fun x : ℝ => x + (β-s)) ⁻¹' C)).toReal = _
  rw [measure_preimage_add_right, measure_preimage_add_right, ← measure_union hbc hc, hAeq]

end
end Hide801
