import Mathlib

/-! Lattice points of an imaginary quadratic order in a disk.
For ω with nonzero imaginary part, the number of x + y ω (x y integers) of modulus squared at most R,
divided by R, tends to a positive constant. -/

namespace SurfaceImaginaryGrowth

open Filter Topology Module MeasureTheory

/-- The two vectors 1, ω are linearly independent over ℝ when ω is not real. -/
lemma linInd_one_omega (ω : ℂ) (hω : ω.im ≠ 0) : LinearIndependent ℝ ![(1 : ℂ), ω] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg Complex.im hst
  have h2 := congrArg Complex.re hst
  simp at h1 h2
  have ht : t = 0 := by
    rcases h1 with h | h
    · exact h
    · exact absurd h hω
  subst ht
  simp at h2
  exact ⟨h2, rfl⟩

/-- An ℝ-basis of ℂ given by 1 and ω. -/
noncomputable def bas (ω : ℂ) (hω : ω.im ≠ 0) : Basis (Fin 2) ℝ ℂ :=
  basisOfLinearIndependentOfCardEqFinrank (linInd_one_omega ω hω)
    (by simp [Complex.finrank_real_complex])

lemma bas_apply (ω : ℂ) (hω : ω.im ≠ 0) (i : Fin 2) : bas ω hω i = ![(1 : ℂ), ω] i := by
  simp [bas]

/-- The lattice ℤ + ℤ ω. -/
noncomputable def lat (ω : ℂ) (hω : ω.im ≠ 0) : Submodule ℤ ℂ :=
  Submodule.span ℤ (Set.range (bas ω hω))

lemma mem_lat (ω : ℂ) (hω : ω.im ≠ 0) (z : ℂ) :
    z ∈ lat ω hω ↔ ∃ x y : ℤ, z = x + y * ω := by
  unfold lat
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c 0, c 1, ?_⟩
    rw [← hc, Fin.sum_univ_two, bas_apply, bas_apply]
    simp [zsmul_eq_mul]
  · rintro ⟨x, y, rfl⟩
    refine ⟨![x, y], ?_⟩
    rw [Fin.sum_univ_two, bas_apply, bas_apply]
    simp [zsmul_eq_mul]

instance (ω : ℂ) (hω : ω.im ≠ 0) : DiscreteTopology (lat ω hω) := by
  unfold lat; infer_instance

instance (ω : ℂ) (hω : ω.im ≠ 0) : IsZLattice ℝ (lat ω hω) := by
  unfold lat; infer_instance

lemma set_eq (ω : ℂ) (hω : ω.im ≠ 0) (R : ℝ) :
    ({x ∈ (Set.univ : Set ℂ) | ‖x‖ ^ 2 ≤ R} ∩ (lat ω hω : Set ℂ)) =
      {z : ℂ | (∃ x y : ℤ, z = x + y * ω) ∧ ‖z‖ ^ 2 ≤ R} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and, SetLike.mem_coe,
    mem_lat]
  tauto

lemma unit_set_eq : {x ∈ (Set.univ : Set ℂ) | ‖x‖ ^ 2 ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro h
    nlinarith [norm_nonneg z]
  · intro h
    nlinarith [norm_nonneg z]

/-- Main disk count: #{z ∈ ℤ + ℤ ω : ‖z‖² ≤ R} / R → κ > 0. -/
theorem disk_count (ω : ℂ) (hω : ω.im ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ Tendsto (fun R : ℝ =>
      (Nat.card {z : ℂ | (∃ x y : ℤ, z = x + y * ω) ∧ ‖z‖ ^ 2 ≤ R} : ℝ) / R) atTop (𝓝 κ) := by
  have key := ZLattice.covolume.tendsto_card_le_div' (E := ℂ) (lat ω hω)
    (X := Set.univ) (F := fun x : ℂ => ‖x‖ ^ 2)
    (by intro x r _ _; exact Set.mem_univ _)
    (by
      intro x r hr
      rw [Complex.finrank_real_complex, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      ring)
    (by rw [unit_set_eq]; exact Metric.isBounded_closedBall)
    (by rw [unit_set_eq]; exact Metric.isClosed_closedBall.measurableSet)
    (by
      rw [unit_set_eq]
      apply measure_mono_null (Metric.frontier_closedBall_subset_sphere (x := (0:ℂ)) (ε := 1))
      exact Measure.addHaar_sphere _ _ _)
  refine ⟨volume.real {x | x ∈ (Set.univ : Set ℂ) ∧ ‖x‖ ^ 2 ≤ 1} /
      ZLattice.covolume (lat ω hω) volume, ?_, ?_⟩
  · apply div_pos
    · rw [unit_set_eq, measureReal_def]
      apply ENNReal.toReal_pos
      · exact (Metric.measure_closedBall_pos _ _ one_pos).ne'
      · exact measure_closedBall_lt_top.ne
    · exact ZLattice.covolume_pos _ _
  · simpa only [set_eq] using key

end SurfaceImaginaryGrowth
