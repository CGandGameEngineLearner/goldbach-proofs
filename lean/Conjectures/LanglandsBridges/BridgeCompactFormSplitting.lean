import Mathlib

theorem Conjectures.LanglandsBridges.BridgeCompactFormSplitting : (by
  classical
  exact
    ∀ (G K V : Type) [Group G] [Group K] [TopologicalSpace K]
      [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) (j : K →* G),
      (∀ x : V, ∀ l : Module.Dual ℂ V, Continuous (fun k => l (ρ (j k) x))) →
      (∀ x : V, ∀ l : Module.Dual ℂ V, (∀ k, l (ρ (j k) x) = 0) → ∀ g, l (ρ g x) = 0) →
      ∀ W : Submodule ℂ V, (∀ g x, x ∈ W → ρ g x ∈ W) →
        ∃ U : Submodule ℂ V, IsCompl W U ∧ ∀ g x, x ∈ U → ρ g x ∈ U) := by
  classical
  intro G K V _ _ _ _ _ _ _ _ _ ρ j hcont hzar W hW
  let b := Module.finBasis ℂ V
  obtain ⟨W₀, hW₀⟩ := Submodule.exists_isCompl W
  let P₀ : V →ₗ[ℂ] V := W.subtype.comp (W.projectionOnto W₀ hW₀)
  have hP₀_mem : ∀ x, P₀ x ∈ W := fun x => (W.projectionOnto W₀ hW₀ x).property
  have hP₀_id : ∀ w ∈ W, P₀ w = w := fun w hw => by
    change (W.projectionOnto W₀ hW₀ w : V) = w
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hW₀ ⟨w, hw⟩)
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : MeasureTheory.Measure K :=
    MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  have hμ_univ : μ Set.univ = 1 :=
    MeasureTheory.Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts K))
  have : MeasureTheory.IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let f : V → K → V := fun x k => ρ (j k) (P₀ (ρ (j k⁻¹) x))
  have hcont_f : ∀ (x : V) (l : Module.Dual ℂ V), Continuous (fun k => l (f x k)) := by
    intro x l
    have heq : (fun k => l (f x k)) =
        fun k => ∑ i, b.coord i (ρ (j k⁻¹) x) * l (ρ (j k) (P₀ (b i))) := by
      ext k
      have hx : ρ (j k⁻¹) x = ∑ i, b.coord i (ρ (j k⁻¹) x) • b i := (b.sum_repr (ρ (j k⁻¹) x)).symm
      dsimp only [f]
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [heq]
    have hsum_cont : ∀ s : Finset (Fin (Module.finrank ℂ V)),
        Continuous (fun k => ∑ i ∈ s, b.coord i (ρ (j k⁻¹) x) * l (ρ (j k) (P₀ (b i)))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (((hcont x (b.coord a)).comp continuous_inv).mul (hcont (P₀ (b a)) l)).add ih
    exact hsum_cont Finset.univ
  have hint_f : ∀ (x : V) (l : Module.Dual ℂ V), MeasureTheory.Integrable (fun k => l (f x k)) μ :=
    fun x l => (hcont_f x l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_add : ∀ x y k, f (x + y) k = f x k + f y k := fun x y k => by
    simp [f, map_add]
  have hf_smul : ∀ (c : ℂ) x k, f (c • x) k = c • f x k := fun c x k => by
    simp [f, map_smul]
  let P : V →ₗ[ℂ] V :=
    { toFun := fun x => ∑ i, (∫ k, b.coord i (f x k) ∂μ) • b i
      map_add' := fun x y => by
        simp_rw [hf_add, map_add]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MeasureTheory.integral_add (hint_f x (b.coord i)) (hint_f y (b.coord i)), add_smul]
      map_smul' := fun c x => by
        simp_rw [hf_smul, map_smul, smul_eq_mul]
        simp only [RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MeasureTheory.integral_const_mul] }
  have hP_dual : ∀ (l : Module.Dual ℂ V) (x : V), l (P x) = ∫ k, l (f x k) ∂μ := by
    intro l x
    change l (∑ i, (∫ k, b.coord i (f x k) ∂μ) • b i) = _
    rw [map_sum]
    have hsum : ∀ k, l (f x k) = ∑ i, b.coord i (f x k) * l (b i) := by
      intro k
      have hk : f x k = ∑ i, b.coord i (f x k) • b i := (b.sum_repr (f x k)).symm
      conv_lhs => rw [hk]
      simp only [map_sum, map_smul, smul_eq_mul]
    simp_rw [hsum]
    have hint_sum : ∀ s : Finset (Fin (Module.finrank ℂ V)),
        (∫ k, ∑ i ∈ s, b.coord i (f x k) * l (b i) ∂μ) =
        ∑ i ∈ s, (∫ k, b.coord i (f x k) ∂μ) * l (b i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hi : MeasureTheory.Integrable (fun k => b.coord a (f x k) * l (b a)) μ :=
          (hint_f x (b.coord a)).mul_const (l (b a))
        have hs : MeasureTheory.Integrable (fun k => ∑ i ∈ s, b.coord i (f x k) * l (b i)) μ := by
          clear ha ih hi
          induction s using Finset.induction_on with
          | empty => simp
          | insert c t hc iht =>
            simp_rw [Finset.sum_insert hc]
            exact ((hint_f x (b.coord c)).mul_const (l (b c))).add iht
        rw [MeasureTheory.integral_add hi hs, MeasureTheory.integral_mul_const, ih]
    rw [hint_sum Finset.univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  have hvec_eq : ∀ v w : V, (∀ i, b.coord i v = b.coord i w) → v = w := by
    intro v w h
    exact b.repr.injective (Finsupp.ext fun i => by simpa [Module.Basis.coord_apply] using h i)
  have hP_mem : ∀ x, P x ∈ W := by
    intro x
    have hfix : P₀ (P x) = P x := by
      refine hvec_eq _ _ fun i => ?_
      let l : Module.Dual ℂ V := b.coord i - (b.coord i).comp P₀
      have hl : l (P x) = 0 := by
        rw [hP_dual]
        have hz : ∀ k, l (f x k) = 0 := by
          intro k
          have hmem : f x k ∈ W := hW (j k) _ (hP₀_mem _)
          simp [l, hP₀_id _ hmem]
        simp [hz]
      exact (sub_eq_zero.mp hl).symm
    rw [← hfix]
    exact hP₀_mem (P x)
  have hP_id : ∀ w ∈ W, P w = w := by
    intro w hw
    refine hvec_eq _ _ fun i => ?_
    rw [hP_dual]
    have hconst : ∀ k, b.coord i (f w k) = b.coord i w := by
      intro k
      have hw' : ρ (j k⁻¹) w ∈ W := hW (j k⁻¹) w hw
      have hfk : f w k = w := by
        change ρ (j k) (P₀ (ρ (j k⁻¹) w)) = w
        rw [hP₀_id _ hw']
        change (ρ (j k) * ρ (j k⁻¹)) w = w
        rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
        rfl
      rw [hfk]
    simp [hconst]
  have hP_equiv : ∀ (h : K) (x : V), P (ρ (j h) x) = ρ (j h) (P x) := by
    intro h x
    refine hvec_eq _ _ fun i => ?_
    rw [hP_dual]
    have hshift : ∀ k, f (ρ (j h) x) k = ρ (j h) (f x (h⁻¹ * k)) := by
      intro k
      dsimp [f]
      have h1 : ρ (j k⁻¹) (ρ (j h) x) = ρ (j (h⁻¹ * k)⁻¹) x := by
        change (ρ (j k⁻¹) * ρ (j h)) x = ρ (j (h⁻¹ * k)⁻¹) x
        rw [← map_mul, ← map_mul]
        congr 2
        simp [mul_inv_rev]
      rw [h1]
      change ρ (j k) (P₀ (ρ (j (h⁻¹ * k)⁻¹) x)) = (ρ (j h) * ρ (j (h⁻¹ * k))) (P₀ (ρ (j (h⁻¹ * k)⁻¹) x))
      rw [← map_mul, ← map_mul, mul_inv_cancel_left]
    simp_rw [hshift]
    let lh : Module.Dual ℂ V := (b.coord i).comp (ρ (j h))
    have hmul : (∫ k, lh (f x (h⁻¹ * k)) ∂μ) = ∫ k, lh (f x k) ∂μ :=
      MeasureTheory.integral_mul_left_eq_self (fun k => lh (f x k)) h⁻¹
    change (∫ k, lh (f x (h⁻¹ * k)) ∂μ) = lh (P x)
    rw [hmul, ← hP_dual]
  refine ⟨LinearMap.ker P, ?_, ?_⟩
  · refine ⟨Submodule.disjoint_def.mpr fun x hxW hxU => ?_,
      Submodule.codisjoint_iff_exists_add_eq.mpr fun x => ⟨P x, x - P x, hP_mem x, ?_, by simp⟩⟩
    · have : P x = 0 := hxU
      rwa [hP_id x hxW] at this
    · show P (x - P x) = 0
      rw [map_sub, hP_id (P x) (hP_mem x), sub_self]
  · intro g x hxU
    show P (ρ g x) = 0
    refine hvec_eq _ _ fun i => ?_
    let l' : Module.Dual ℂ V := (b.coord i).comp P
    have hl' : ∀ k, l' (ρ (j k) x) = 0 := by
      intro k
      have hx0 : P x = 0 := hxU
      change b.coord i (P (ρ (j k) x)) = 0
      rw [hP_equiv, hx0, map_zero, map_zero]
    simpa [l'] using hzar x l' hl' g
