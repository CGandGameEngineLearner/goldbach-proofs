import Mathlib

theorem Conjectures.LanglandsBridges.BridgeV2FactorCuspidalPullback : (by
  classical
  exact
    ∀ (I : Type) [Fintype I] (E : Type) [Group E] [TopologicalSpace E]
      (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      (p : E →* (∀ i, G i)) (χ : E →* ℂˣ)
      (Γ K : Subgroup E) (D : ∀ i, Subgroup (G i))
      (f : ∀ i, G i → ℂ),
    Continuous p → IsLocallyConstant χ →
    (∀ i, IsLocallyConstant (f i)) →
    (∀ i, ∃ x ∈ D i, f i x ≠ 0) →
    (∀ y : ∀ i, G i, (∀ i, y i ∈ D i) → ∃ x, p x = y) →
    (∀ γ ∈ Γ, χ γ = 1 ∧ ∀ i x, f i (p γ i * x) = f i x) →
    (∀ k ∈ K, χ k = 1 ∧ ∀ i x, f i (x * p k i) = f i x) →
    let F := fun x => (χ x : ℂ) * ∏ i, f i (p x i)
    F ≠ 0 ∧ IsLocallyConstant F ∧
    (∀ γ ∈ Γ, ∀ x, F (γ*x) = F x) ∧ (∀ k ∈ K, ∀ x, F (x*k) = F x) ∧
    (∀ (n : I → ℕ) (r : ∀ i, Fin (n i) → G i)
      (t : (∀ i, Fin (n i)) → E) (c : ∀ i, Fin (n i) → ℂ)
      (b : I → ℂ) (a : ℂ),
      (∀ j i, p (t j) i = r i (j i)) →
      (∀ j, (χ (t j) : ℂ) = a) →
      (∀ i x, ∑ j, c i j * f i (x * r i j) = b i * f i x) →
      ∀ x, ∑ j, (∏ i, c i (j i)) * F (x * t j) = (a * ∏ i, b i) * F x) ∧
    (∀ (A : I → Type) [∀ i, MeasurableSpace (A i)]
      (μ : ∀ i, MeasureTheory.Measure (A i)) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
      (u : (∀ i, A i) → E) (v : ∀ i, A i → G i),
      (∀ y i, p (u y) i = v i (y i)) → (∀ y, χ (u y) = 1) →
      (∀ i x, MeasureTheory.Integrable (fun z => f i (v i z * x)) (μ i)) →
      (∃ i, ∀ x, (∫ z, f i (v i z * x) ∂(μ i)) = 0) →
      ∀ x, (∫ y, F (u y * x) ∂(MeasureTheory.Measure.pi μ)) = 0)) := by
  classical
  intro I _ E _ _ G _ _ p χ Γ K D f hp hχ hf hne hsurj hΓ hK F
  have hF : ∀ x, F x = (χ x : ℂ) * ∏ i, f i (p x i) := fun x => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · choose y hy1 hy2 using hne
    obtain ⟨x, hx⟩ := hsurj y hy1
    intro h
    have h1 := congrFun h x
    rw [hF, hx] at h1
    exact mul_ne_zero (χ x).ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hy2 i) h1
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h1 := (IsLocallyConstant.iff_eventually_eq _).1 hχ x
    have h2 : ∀ᶠ y in nhds x, ∀ i, f i (p y i) = f i (p x i) := by
      rw [Filter.eventually_all]
      intro i
      exact (IsLocallyConstant.iff_eventually_eq _).1
        ((hf i).comp_continuous ((continuous_apply i).comp hp)) x
    filter_upwards [h1, h2] with y h3 h4
    rw [hF, hF, h3, Finset.prod_congr rfl fun i _ => h4 i]
  · intro γ hγ x
    rw [hF, hF, map_mul, (hΓ γ hγ).1, one_mul, map_mul]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (hΓ γ hγ).2 i _)
  · intro k hk x
    rw [hF, hF, map_mul, (hK k hk).1, mul_one, map_mul]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (hK k hk).2 i _)
  · intro n r t c b a ht ha hc x
    have h1 : ∀ j : (∀ i, Fin (n i)), (∏ i, c i (j i)) * F (x * t j) =
        ((χ x : ℂ) * a) * ∏ i, (c i (j i) * f i (p x i * r i (j i))) := by
      intro j
      have h2 : ∏ i, f i (p (x * t j) i) = ∏ i, f i (p x i * r i (j i)) :=
        Finset.prod_congr rfl fun i _ => by rw [map_mul, Pi.mul_apply, ht]
      rw [hF, h2, map_mul, Units.val_mul, ha, Finset.prod_mul_distrib]
      ring
    have h3 : ∑ j : (∀ i, Fin (n i)), ∏ i, (c i (j i) * f i (p x i * r i (j i))) =
        ∏ i, (b i * f i (p x i)) := by
      rw [← Finset.prod_congr rfl fun i _ => hc i (p x i), Finset.prod_univ_sum,
        Fintype.piFinset_univ]
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, h3, Finset.prod_mul_distrib, hF]
    ring
  · intro A _ μ _ u v hu hχu hint hz x
    obtain ⟨i, hi⟩ := hz
    have h1 : (fun y => F (u y * x)) =
        fun y => (χ x : ℂ) * ∏ i, (fun z => f i (v i z * p x i)) (y i) := by
      funext y
      rw [hF, map_mul, hχu, one_mul]
      refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
      rw [map_mul, Pi.mul_apply, hu]
    rw [h1, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_fintype_prod_eq_prod (fun i z => f i (v i z * p x i)),
      Finset.prod_eq_zero (Finset.mem_univ i) (hi (p x i)), mul_zero]
