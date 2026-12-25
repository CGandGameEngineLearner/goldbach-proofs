import Mathlib
import Conjectures.Bsd.ClosureUpperAirSqvfV1

theorem Conjectures.Bsd.UpperSvSqSamplingWindow : (Conjectures.Bsd.UpperAirSqVfV1.SqCore.SvSqSamplingWindow) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ p f t ht hp hf
    rw [le_div_iff₀ ht, Finset.sum_mul]
    calc
      ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), p ω * t
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), p ω * f ω := by
            apply Finset.sum_le_sum
            intro ω hω
            have htf : t ≤ f ω := (Finset.mem_filter.mp hω).2
            exact mul_le_mul_of_nonneg_left htf (hp ω)
      _ ≤ ∑ ω : Ω, p ω * f ω := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro ω
            exact mul_nonneg (hp ω) (hf ω)
  · intro Ω _ p f μ σ t ht _ hp hvar
    have hmarkov :
        (∑ ω ∈ Finset.univ.filter (fun ω => t ^ 2 ≤ (f ω - μ) ^ 2), p ω) ≤
          (∑ ω : Ω, p ω * (f ω - μ) ^ 2) / t ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos ht), Finset.sum_mul]
      calc
        ∑ ω ∈ Finset.univ.filter (fun ω => t ^ 2 ≤ (f ω - μ) ^ 2), p ω * t ^ 2
            ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ^ 2 ≤ (f ω - μ) ^ 2), p ω * (f ω - μ) ^ 2 := by
              apply Finset.sum_le_sum
              intro ω hω
              exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (hp ω)
        _ ≤ ∑ ω : Ω, p ω * (f ω - μ) ^ 2 := by
              apply Finset.sum_le_univ_sum_of_nonneg
              intro ω
              exact mul_nonneg (hp ω) (sq_nonneg _)
    have hfilt :
        Finset.univ.filter (fun ω => t ≤ |f ω - μ|) =
          Finset.univ.filter (fun ω => t ^ 2 ≤ (f ω - μ) ^ 2) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hsq := mul_self_le_mul_self ht.le h
        simpa [sq, sq_abs] using hsq
      · intro h
        have habs : |t| ≤ |f ω - μ| := sq_le_sq.mp h
        simpa [abs_of_pos ht] using habs
    rw [hfilt]
    exact hmarkov.trans (div_le_div_of_nonneg_right hvar (sq_nonneg t))
  · intro ι Ω _ _ s t p hp
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion :
          (∑ ω ∈ t a ∪ s.biUnion t, p ω) ≤
            (∑ ω ∈ t a, p ω) + (∑ ω ∈ s.biUnion t, p ω) := by
        have hsub :
            (∑ ω ∈ t a ∪ s.biUnion t, p ω) + (∑ ω ∈ t a ∩ s.biUnion t, p ω) =
              (∑ ω ∈ t a, p ω) + (∑ ω ∈ s.biUnion t, p ω) :=
          Finset.sum_union_inter
        have hnonneg : 0 ≤ ∑ ω ∈ t a ∩ s.biUnion t, p ω :=
          Finset.sum_nonneg (fun ω _ => hp ω)
        linarith
      linarith
