import Mathlib

open Finset Module Submodule

namespace RankDescent

variable {ι E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Quotient away subsets carrying too much weight for their rank.
The remaining nonzero images span a positive-dimensional space and
no subset exceeds its proportional share of the surviving weight. -/
theorem sparse_quotient (S : Finset ι) (v : ι → E) (w : ι → ℕ)
    (hr : 0 < finrank ℝ E) (hspan : span ℝ (v '' (S : Set ι)) = ⊤)
    (hw : ∀ i ∈ S, 0 < w i) :
    ∃ (r : ℕ) (T : E →ₗ[ℝ] EuclideanSpace ℝ (Fin r)) (I : Finset ι),
      0 < r ∧ (∀ i, i ∈ I ↔ i ∈ S ∧ T (v i) ≠ 0) ∧
      (∑ i ∈ I, w i) * finrank ℝ E ≤ (∑ i ∈ S, w i) * r ∧
      span ℝ ((T ∘ v) '' (I : Set ι)) = ⊤ ∧
      (∀ A ⊆ I, (∑ i ∈ A, w i) * r ≤
        (∑ i ∈ I, w i) * finrank ℝ (span ℝ ((T ∘ v) '' (A : Set ι)))) := by
  classical
  -- The cardinality decreases even when the offending subset consists of zeros.
  induction hn : S.card using Nat.strong_induction_on generalizing E S with
  | ind n ih =>
    by_cases h : ∀ A ⊆ S, (∑ i ∈ A, w i) * finrank ℝ E ≤
        (∑ i ∈ S, w i) * finrank ℝ (span ℝ (v '' (A : Set ι)))
    · -- A balanced family has no zero vector, by the singleton inequalities.
      let T := LinearEquiv.ofFinrankEq E (EuclideanSpace ℝ (Fin (finrank ℝ E)))
        finrank_euclideanSpace_fin.symm
      refine ⟨finrank ℝ E, T.toLinearMap, S, hr, ?_, le_rfl, ?_, ?_⟩
      · intro i
        refine ⟨fun hi => ⟨hi, ?_⟩, fun hi => hi.1⟩
        intro hz
        have hz' : v i = 0 := T.map_eq_zero_iff.mp hz
        have hp := h {i} (singleton_subset_iff.mpr hi)
        have hk := Nat.mul_pos (hw i hi) hr
        rw [sum_singleton, Finset.coe_singleton, Set.image_singleton,
          span_singleton_eq_bot.mpr hz', finrank_bot, Nat.mul_zero] at hp
        exact hk.not_ge hp
      · rw [Set.image_comp, ← Submodule.map_span, hspan, Submodule.map_top, T.range]
      · intro A hA
        rw [Set.image_comp, ← Submodule.map_span, ← (T.submoduleMap _).finrank_eq]
        exact h A hA
    push Not at h
    obtain ⟨A, hA, hbad⟩ := h
    let U := span ℝ (v '' (A : Set ι))
    have hzero (i : ι) (hi : i ∈ A) : U.mkQ (v i) = 0 := by
      rw [mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact subset_span ⟨i, hi, rfl⟩
    -- Delete only A. Any extra zeros created here are dealt with by induction.
    have hsp : span ℝ ((U.mkQ ∘ v) '' ((S \ A : Finset ι) : Set ι)) = ⊤ := by
      apply top_unique
      have htop : map U.mkQ (span ℝ (v '' (S : Set ι))) = ⊤ := by
        rw [hspan, Submodule.map_top, LinearMap.range_eq_top.mpr U.mkQ_surjective]
      rw [← htop, map_span_le]
      rintro _ ⟨i, hi, rfl⟩
      by_cases hiA : i ∈ A
      · rw [hzero i hiA]
        exact zero_mem _
      · exact subset_span ⟨i, mem_sdiff.mpr ⟨hi, hiA⟩, rfl⟩
    have hdrop : (S \ A).card < n := by
      have hne : A.Nonempty := by
        by_contra! hem
        simp [hem] at hbad
      have hsum := card_sdiff_add_card_eq_card hA
      have hcard := card_pos.mpr hne
      omega
    have hless : finrank ℝ U < finrank ℝ E :=
      Nat.lt_of_mul_lt_mul_left
        (hbad.trans_le (Nat.mul_le_mul_right _ (sum_le_sum_of_subset hA)))
    have hdim := U.finrank_quotient_add_finrank
    have hpos : 0 < finrank ℝ (E ⧸ U) := by omega
    -- Subtracting A and its rank cannot increase weight per dimension.
    have hquot : (∑ i ∈ S \ A, w i) * finrank ℝ E ≤
        (∑ i ∈ S, w i) * finrank ℝ (E ⧸ U) := by
      have htotal := sum_sdiff (f := w) hA
      apply Nat.add_le_add_iff_right (n := (∑ i ∈ S, w i) * finrank ℝ U) |>.mp
      rw [← Nat.mul_add, hdim]
      exact (Nat.add_le_add_left hbad.le _).trans
        (le_of_eq (by rw [← Nat.add_mul, htotal]))
    obtain ⟨r, T, I, hr', hI, hmass, htop, hdens⟩ :=
      ih _ hdrop (S \ A) (U.mkQ ∘ v) hpos hsp
        (fun i hi => hw i (mem_sdiff.mp hi).1) rfl
    refine ⟨r, T.comp U.mkQ, I, hr', ?_, ?_, htop, hdens⟩
    · intro i
      rw [hI i, mem_sdiff]
      refine ⟨fun hi => ⟨hi.1.1, hi.2⟩, fun hi => ⟨⟨hi.1, ?_⟩, hi.2⟩⟩
      intro hiA
      exact hi.2 (by rw [LinearMap.comp_apply, hzero i hiA, map_zero])
    · apply Nat.le_of_mul_le_mul_left _ hpos
      calc
        _ = ((∑ i ∈ I, w i) * finrank ℝ (E ⧸ U)) * finrank ℝ E := by ring
        _ ≤ ((∑ i ∈ S \ A, w i) * r) * finrank ℝ E := Nat.mul_le_mul_right _ hmass
        _ = ((∑ i ∈ S \ A, w i) * finrank ℝ E) * r := by ring
        _ ≤ ((∑ i ∈ S, w i) * finrank ℝ (E ⧸ U)) * r := Nat.mul_le_mul_right _ hquot
        _ = _ := by ring

end RankDescent
