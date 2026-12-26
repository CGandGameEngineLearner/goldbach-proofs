import Mathlib

theorem Conjectures.GeneralizedRamanujan.RemoteConvolution : (by
  classical
  exact ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsMulLeftInvariant μ] (K L : Subgroup G) (g x : G), MeasurableSet (L : Set G) → μ (L : Set G) ≠ ⊤ → (∀ l ∈ L, g⁻¹*l*g ∈ K) → (∫ t, if (∃ k ∈ K, ∃ j ∈ L, t=k*g⁻¹*j) ∧ x*t ∈ L then (1:ℝ) else 0 ∂μ)=(if g⁻¹*x ∈ K then (μ (L : Set G)).toReal else 0)) := by
  classical
  intro G _ _ _ μ _ K L g x hLmeas hLfin hconj
  have hiff : ∀ t : G, ((∃ k ∈ K, ∃ j ∈ L, t = k * g⁻¹ * j) ∧ x * t ∈ L) ↔
      (g⁻¹ * x ∈ K ∧ x * t ∈ L) := by
    intro t
    constructor
    · rintro ⟨⟨k, hk, j, hj, rfl⟩, hxt⟩
      refine ⟨?_, hxt⟩
      have h1 : x * k * g⁻¹ ∈ L := by
        have hmul : x * (k * g⁻¹ * j) * j⁻¹ ∈ L := L.mul_mem hxt (L.inv_mem hj)
        simpa [mul_assoc] using hmul
      have h2 : g⁻¹ * (x * k * g⁻¹) * g ∈ K := hconj _ h1
      have h3 : g⁻¹ * x * k ∈ K := by simpa [mul_assoc] using h2
      have h4 : (g⁻¹ * x * k) * k⁻¹ ∈ K := K.mul_mem h3 (K.inv_mem hk)
      simpa [mul_assoc] using h4
    · rintro ⟨hgx, hxt⟩
      refine ⟨⟨(g⁻¹ * x)⁻¹, K.inv_mem hgx, x * t, hxt, by group⟩, hxt⟩
  by_cases hgx : g⁻¹ * x ∈ K
  · have hfn : (fun t : G => if (∃ k ∈ K, ∃ j ∈ L, t = k * g⁻¹ * j) ∧ x * t ∈ L then (1 : ℝ) else 0) =
        Set.indicator ((fun t : G => x * t) ⁻¹' (L : Set G)) (fun _ => (1 : ℝ)) := by
      ext t
      rw [Set.indicator_apply]
      simp [hiff t, hgx]
    rw [if_pos hgx, hfn]
    have hm : MeasurableSet ((fun t : G => x * t) ⁻¹' (L : Set G)) :=
      (measurable_const_mul x) hLmeas
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one]
    rw [MeasureTheory.measureReal_def, MeasureTheory.measure_preimage_mul μ x (L : Set G)]
  · have hfn : (fun t : G => if (∃ k ∈ K, ∃ j ∈ L, t = k * g⁻¹ * j) ∧ x * t ∈ L then (1 : ℝ) else 0) = 0 := by
      ext t
      simp [hiff t, hgx]
    rw [if_neg hgx, hfn]
    simp
