import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion.GVWeightContinuous
import Conjectures.SampleCompression.LinearVotingUnion.GVGridRank
import Conjectures.SampleCompression.LinearVotingUnion.GVGridActivation

namespace GV.Grid

open Finset

/-- A uniformly bounded order variation gives one vote on a linear number
of anchors. At a fixed point every nearest representative is included
with probability one, and the rank coordinates control the remaining error. -/
theorem low {P : Type} [LinearOrder P] (S : Finset P) (L : Finset P → P → Bool) (M : ℕ)
    (hl : ∀ U ⊆ S, ∀ x ∈ U, L U x = true)
    (h : ∀ U ⊆ S, ∃ r : P → ℝ, (∀ i ∈ S, 0 ≤ r i ∧ r i ≤ M) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → r i + (if L U i = L U j then 0 else 1) ≤ r j)
    (brouwer : ∀ (I : Type) [Fintype I] (F : (I → ℝ) → I → ℝ),
      Continuous F → (∀ a i, F a i ∈ Set.Icc (0:ℝ) 1) → ∃ a, F a = a) :
    ∃ K ⊆ S, K.card ≤ 2 * (8 * (M+1) + 1) ∧ ∃ w : Finset P → ℝ,
      (∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1 ∧
      ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p = true then w U else 0 := by
  classical
  obtain ⟨w, hc, hn, htot, hw⟩ := weights S
  obtain ⟨t, ht, hinj, hlo, hhi, hgap⟩ := rank_coordinates S L M h w hc hn htot
  obtain ⟨G, hG, hbox, hcard, hrep⟩ := activation (M+1) t ht hinj hlo hhi
  obtain ⟨a, ha⟩ := brouwer ↥S G hG hbox
  let K := (univ.filter fun i : ↥S => 0 < a i).image Subtype.val
  have hKS : K ⊆ S := image_subset_iff.mpr (fun i _ => i.property)
  have hK : K.card ≤ 2 * (8 * (M+1) + 1) := by
    have hc' := hcard a
    rw [ha] at hc'
    exact card_image_le.trans hc'
  have hzero : ∀ U ∈ S.powerset, U ∉ K.powerset → w a U = 0 := by
    intro U hU hout
    by_contra hne
    have hp : 0 < w a U := lt_of_le_of_ne (hn a U) (Ne.symm hne)
    apply hout
    apply mem_powerset.mpr
    intro x hx
    let i : ↥S := ⟨x, mem_powerset.mp hU hx⟩
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (hw a U hU hp i).1 hx⟩, rfl⟩
  refine ⟨K, hKS, hK, w a, fun U _ => hn a U, ?_, ?_⟩
  · exact (sum_subset (powerset_mono.mpr hKS) hzero).trans (htot a)
  · intro p hp
    let i : ↥S := ⟨p, hp⟩
    obtain ⟨j, hj, hdist⟩ := hrep a i
    rw [ha] at hj
    have heq : (∑ U ∈ K.powerset, if L U p = true then w a U else 0) =
        ∑ U ∈ S.powerset, if L U p = true then w a U else 0 := by
      apply sum_subset (powerset_mono.mpr hKS)
      intro U hU hout
      simp [hzero U hU hout]
    rw [heq]
    have hsum : (∑ U ∈ S.powerset, if L U p = true then w a U else 0) +
        (∑ U ∈ S.powerset, w a U * (if L U i.val = L U j.val then 0 else 1)) = 1 := by
      rw [← sum_add_distrib]
      refine Eq.trans ?_ (htot a)
      apply sum_congr rfl
      intro U hU
      rcases (hn a U).eq_or_lt with hz | hu
      · simp [← hz]
      · have hj' := hl U (mem_powerset.mp hU) j.val ((hw a U hU hu j).2 hj)
        simp only [i, hj']
        split <;> simp
    have hbad := le_trans (hgap a i j) hdist
    linarith only [hsum, hbad]

end GV.Grid
