import Mathlib

theorem Conjectures.EdgePublic.TypeiiRigidZeroLocus : (by
  classical
  exact (∀ (Z : Set (EuclideanSpace ℝ (Fin 2))), Z.Nonempty → IsCompact Z →
  (∀ x, x ∉ Z → ∃ v : EuclideanSpace ℝ (Fin 2), ∃ a : ℝ,
    0 < a ∧ ∀ z ∈ Z, a ≤ inner ℝ v (x-z)) →
  (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → (∀ z ∈ Z, dist z y ≤ dist x y) →
    ∃ q : ℝ → ℝ, (∀ t : ℝ, x + t • (x-y) ∈ Z → q t = 0) ∧
      ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun t => q t / t^2)
        (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds c)) →
  ∃ z, Z = {z})) := by
  classical
  intro Z hn hk hs hq
  obtain ⟨y,hy⟩ := hn
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn ⟨y,hy⟩ (continuous_id.dist (continuous_const (y := y))).continuousOn
  have hmx : ∀ z ∈ Z, dist z y ≤ dist x y := fun _ hz => hm hz
  refine ⟨y,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hy)⟩
  intro z hz
  by_cases ee : x = y
  · have h := hmx z hz
    rw [ee,dist_self] at h
    exact Set.mem_singleton_iff.mpr (dist_le_zero.mp h)
  obtain ⟨q,hq0,c,hc,ht⟩ := hq x hx y hy ee hmx
  have ht' : Filter.Tendsto (fun t => q t / t^2) (nhdsWithin 0 (Set.Iio (0:ℝ))) (nhds c) :=
    ht.mono_left (nhdsWithin_mono _ (fun _ h => ne_of_lt h))
  have ho : ∀ᶠ t in nhdsWithin 0 (Set.Iio (0:ℝ)), -1 < t :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds (by norm_num))
  obtain ⟨t,htp,ht1,ht2⟩ := ((ht'.eventually (lt_mem_nhds hc)).and (ho.and self_mem_nhdsWithin)).exists
  change t < 0 at ht2
  have hmem : x + t • (x-y) ∈ Z := by
    by_contra h
    obtain ⟨v,a,ha,hv⟩ := hs _ h
    have hh := hv x hx
    have hg := hv y hy
    rw [add_sub_cancel_left, real_inner_smul_right] at hh
    rw [add_sub_right_comm,inner_add_right,real_inner_smul_right] at hg
    nlinarith only [ha, mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+t by linarith),
      mul_le_mul_of_nonneg_left hg (neg_nonneg.mpr ht2.le)]
  rw [hq0 t hmem, zero_div] at htp
  exact (lt_irrefl _ htp).elim