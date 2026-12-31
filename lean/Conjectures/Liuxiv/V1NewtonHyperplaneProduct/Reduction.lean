import Mathlib

namespace LiuNwt
open MvPolynomial

theorem reduce {K J : Type} [Field K] [Fintype J] (F : J → MvPolynomial J K)
    (B : MvPolynomial J K) (hB : B ≠ 0) :
    ∃ P : MvPolynomial J K, P ≠ 0 ∧ B ∣ MvPolynomial.aeval F P := by
  classical
  by_cases h : AlgebraicIndependent K F
  · have ht := h.isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id])
    have ha : IsAlgebraic (Algebra.adjoin K (Set.range F)) B := ht.isAlgebraic.1 B
    obtain ⟨r, hr, hd⟩ := ha.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hB)
    have hv : r.val ∈ (aeval F : MvPolynomial J K →ₐ[K] MvPolynomial J K).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact r.property
    obtain ⟨P, hP⟩ := hv
    refine ⟨P, ?_, ?_⟩
    · intro h0
      apply hr
      apply Subtype.ext
      change r.val = 0
      rw [← hP, h0, map_zero]
    · exact dvd_trans hd (dvd_of_eq hP.symm)
  · rw [algebraicIndependent_iff] at h
    push Not at h
    obtain ⟨P,hP,hne⟩ := h
    exact ⟨P,hne,hP.symm ▸ dvd_zero B⟩

end LiuNwt
