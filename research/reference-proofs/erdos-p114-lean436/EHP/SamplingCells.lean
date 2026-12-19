module

public import EHP.SamplingFibers

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal

namespace EHP

theorem samplingAngleCell_unique (k i j : ℕ) (hk : 0 < k) (θ : ℝ)
    (hi : θ ∈ samplingAngleCell k i) (hj : θ ∈ samplingAngleCell k j) : i=j := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hi₁ := (div_lt_iff₀ hkR).mp hi.1
  have hi₂ := (lt_div_iff₀ hkR).mp hi.2
  have hj₁ := (div_lt_iff₀ hkR).mp hj.1
  have hj₂ := (lt_div_iff₀ hkR).mp hj.2
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · have hR : (i : ℝ)+1 ≤ j := by exact_mod_cast h
    nlinarith [Real.pi_pos]
  · have hR : (j : ℝ)+1 ≤ i := by exact_mod_cast h
    nlinarith [Real.pi_pos]

theorem samplingAngleCell_cover (k : ℕ) (hk : 0 < k) (θ : ℝ)
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (he : θ ∉ Set.range (fun j : ℕ => (j : ℝ)*Real.pi/(k : ℝ))) :
    ∃ j ∈ Finset.range k, θ ∈ samplingAngleCell k j := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let t := (k : ℝ)*θ/Real.pi
  have ht : 0 ≤ t := le_of_lt (div_pos (mul_pos hkR hθ.1) Real.pi_pos)
  let j := ⌊t⌋₊
  have hj₁ : (j : ℝ) ≤ t := Nat.floor_le ht
  have hj₂ : t < (j : ℝ)+1 := Nat.lt_floor_add_one t
  have hjk : j < k := by
    apply (Nat.floor_lt ht).mpr
    apply (div_lt_iff₀ Real.pi_pos).mpr
    nlinarith [hθ.2]
  have hjstrict : (j : ℝ) < t := by
    refine lt_of_le_of_ne hj₁ ?_
    intro h
    apply he
    refine ⟨j,?_⟩
    apply (div_eq_iff hkR.ne').mpr
    have hh := (eq_div_iff Real.pi_ne_zero).mp h
    nlinarith [hh]
  refine ⟨j,Finset.mem_range.mpr hjk,?_⟩
  constructor
  · apply (div_lt_iff₀ hkR).mpr
    have hh := (lt_div_iff₀ Real.pi_pos).mp hjstrict
    nlinarith [hh]
  · apply (lt_div_iff₀ hkR).mpr
    have hh := (div_lt_iff₀ Real.pi_pos).mp hj₂
    nlinarith [hh]

theorem samplingAngleCell_subset (k j : ℕ) (hk : 0 < k) (hj : j < k) :
    samplingAngleCell k j ⊆ Ioo (0 : ℝ) Real.pi := by
  intro θ hθ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hjR : (j : ℝ)+1 ≤ k := by exact_mod_cast hj
  constructor
  · exact lt_of_le_of_lt (by positivity) hθ.1
  · apply lt_of_lt_of_le hθ.2
    apply (div_le_iff₀ hkR).mpr
    nlinarith [Real.pi_pos]

theorem sampling_count_sum (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) (hk : 0 < k)
    (θ h : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (he : θ ∉ Set.range (fun j : ℕ => (j : ℝ)*Real.pi/(k : ℝ))) :
    (∑ j ∈ Finset.range k, planeFiberCount (samplingPlaneMap f k j)
      (S \ {z : ℂ | (f z).re=0}) ((θ : ℂ)+(h : ℂ)*Complex.I)) =
      sampledPointCount f S k θ h := by
  obtain ⟨j,hjk,hjθ⟩ := samplingAngleCell_cover k hk θ hθ he
  rw [Finset.sum_eq_single j]
  · exact sampling_branch_count_eq f S k j hk θ h hjθ
  · intro i hi hij
    apply sampling_branch_count_zero f S k i hk θ h
    exact fun hθi => hij (samplingAngleCell_unique k i j hk θ hθi hjθ)
  · exact fun hj => (hj hjk).elim

theorem sampling_count_sum_outside (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) (hk : 0 < k)
    (θ h : ℝ) (hθ : θ ∉ Ioo (0 : ℝ) Real.pi) :
    (∑ j ∈ Finset.range k, planeFiberCount (samplingPlaneMap f k j)
      (S \ {z : ℂ | (f z).re=0}) ((θ : ℂ)+(h : ℂ)*Complex.I)) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  apply sampling_branch_count_zero f S k j hk θ h
  exact fun he => hθ (samplingAngleCell_subset k j hk (Finset.mem_range.mp hj) he)

theorem sampling_count_sum_ae (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) (hk : 0 < k) :
    ∀ᵐ θ : ℝ ∂volume, ∀ h : ℝ,
      (∑ j ∈ Finset.range k, planeFiberCount (samplingPlaneMap f k j)
        (S \ {z : ℂ | (f z).re=0}) ((θ : ℂ)+(h : ℂ)*Complex.I)) =
        (Ioo (0 : ℝ) Real.pi).indicator (fun θ => sampledPointCount f S k θ h) θ := by
  classical
  have hn : volume (Set.range (fun j : ℕ => (j : ℝ)*Real.pi/(k : ℝ)))=0 :=
    (Set.countable_range _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hn] with θ hθ h
  by_cases hi : θ ∈ Ioo (0 : ℝ) Real.pi
  · rw [Set.indicator_of_mem hi]
    exact sampling_count_sum f S k hk θ h hi hθ
  · rw [Set.indicator_of_notMem hi]
    exact sampling_count_sum_outside f S k hk θ h hi

end EHP
