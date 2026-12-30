import Mathlib

theorem Conjectures.LanglandsBridges.WeylShiftInjectiveEvaluation : (by
  classical
  exact
    ∀ (R X W V Y Z J : Type) [CommRing R] [IsDomain R] [Algebra ℂ R]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [AddCommGroup V] [Module ℂ V] [Fintype J]
      (ev : X → R →ₐ[ℂ] ℂ) (p : R) (μ : Z → R) (χ : J → Z → R)
      (E : X → W →ₗ[ℂ] (Y → ℂ)) (φ : X → W →ₗ[ℂ] V) (ct : (Y → ℂ) →ₗ[ℂ] V)
      (D : Submodule ℂ V) (T : Z → Module.End ℂ V) (l : List J),
      (∀ f : R, (∀ x, ev x f = 0) → f = 0) → p ≠ 0 →
      (∀ j, ∃ z, μ z ≠ χ j z) →
      (∀ x w, φ x w ∈ D → w = 0) →
      (∀ x w z, T z (φ x w) = ev x (μ z) • φ x w) →
      (∀ x w (a : J → Z),
        l.foldl (fun v j => T (a j) v - ev x (χ j (a j)) • v)
          (ct (E x w) - φ x w) ∈ D) →
      ∃ x : X, ev x p ≠ 0 ∧ Function.Injective (E x) ∧
        ∃ s : Finset Y, s.card = Module.finrank ℂ W ∧
          ∀ w, (∀ y ∈ s, E x w y = 0) → w = 0) := by
  classical
  intro R X W V Y Z J _ _ _ _ _ _ _ _ _ ev p μ χ E φ ct D T l hsep hp hμ hD hT hfold
  let a : J → Z := fun j => Classical.choose (hμ j)
  have ha : ∀ j : J, μ (a j) - χ j (a j) ≠ 0 := fun j =>
    sub_ne_zero.mpr (Classical.choose_spec (hμ j))
  let q : R := p * ∏ j : J, (μ (a j) - χ j (a j))
  have hq : q ≠ 0 := mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr fun j _ => ha j)
  have ⟨x, hxq⟩ : ∃ x : X, ev x q ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (hsep q h)
  have hxq' : ev x p * ∏ j : J, (ev x (μ (a j)) - ev x (χ j (a j))) ≠ 0 := by
    simpa [q, map_mul, map_prod, map_sub] using hxq
  have hevp : ev x p ≠ 0 := left_ne_zero_of_mul hxq'
  have hdiff : ∀ j : J, ev x (μ (a j)) - ev x (χ j (a j)) ≠ 0 := fun j =>
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hxq')) j (Finset.mem_univ j)
  have hfold_eig : ∀ (L : List J) (c : ℂ) (w : W),
      L.foldl (fun v j => T (a j) v - ev x (χ j (a j)) • v) (c • φ x w) =
        (c * (L.map (fun j => ev x (μ (a j)) - ev x (χ j (a j)))).prod) • φ x w := by
    intro L
    induction L with
    | nil => intro c w; simp
    | cons j rest ih =>
      intro c w
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, map_smul, hT]
      have hstep : c • (ev x (μ (a j)) • φ x w) - ev x (χ j (a j)) • (c • φ x w) =
          (c * (ev x (μ (a j)) - ev x (χ j (a j)))) • φ x w := by
        rw [smul_smul, smul_smul, mul_comm (ev x (χ j (a j))) c, ← sub_smul, mul_sub]
      rw [hstep, ih, mul_assoc]
  have hEinj : Function.Injective (E x) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hmem : l.foldl (fun v j => T (a j) v - ev x (χ j (a j)) • v) ((-1 : ℂ) • φ x w) ∈ D := by
      have := hfold x w a
      simpa [hw] using this
    rw [hfold_eig l (-1) w] at hmem
    have hc : (-1 : ℂ) * (l.map (fun j => ev x (μ (a j)) - ev x (χ j (a j)))).prod ≠ 0 := by
      refine mul_ne_zero (by norm_num) ?_
      exact List.prod_ne_zero (by
        simp only [List.mem_map, not_exists, not_and]
        intro j _
        exact hdiff j)
    have hmem' : φ x w ∈ D := by
      have := D.smul_mem ((-1 : ℂ) * (l.map (fun j => ev x (μ (a j)) - ev x (χ j (a j)))).prod)⁻¹ hmem
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      exact this
    exact hD x w hmem'
  refine ⟨x, hevp, hEinj, ?_⟩
  let f : Y → Module.Dual ℂ W := fun y => (LinearMap.proj y).comp (E x)
  have hco : (Submodule.span ℂ (Set.range f)).dualCoannihilator = ⊥ := by
    ext w
    simp only [Submodule.mem_dualCoannihilator, Submodule.mem_bot]
    refine ⟨fun hw => ?_, fun hw => by subst hw; simp⟩
    have : E x w = 0 := by
      funext y
      exact hw (f y) (Submodule.subset_span ⟨y, rfl⟩)
    exact (injective_iff_map_eq_zero (E x)).mp hEinj w this
  have hspan : Submodule.span ℂ (Set.range f) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range f)), hco]
    simp
  obtain ⟨t, ht_sub, hspan_t, hli⟩ := exists_linearIndependent ℂ (Set.range f)
  rw [hspan] at hspan_t
  let b : Module.Basis t ℂ (Module.Dual ℂ W) :=
    Module.Basis.mk hli (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hspan_t.ge)
  have : Finite t := Module.Finite.finite_basis b
  let : Fintype t := Fintype.ofFinite t
  have hcard_t : Fintype.card t = Module.finrank ℂ W := by
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq]
  let g : t → Y := fun ψ => Classical.choose (ht_sub ψ.2)
  have hg : ∀ ψ : t, f (g ψ) = ψ.1 := fun ψ => Classical.choose_spec (ht_sub ψ.2)
  have hginj : Function.Injective g := fun ψ₁ ψ₂ h => by
    apply Subtype.ext
    rw [← hg ψ₁, ← hg ψ₂, h]
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, hcard_t]
  · intro w hw
    have hzero : ∀ ψ : Module.Dual ℂ W, ψ w = 0 := by
      intro ψ
      have hmem : ψ ∈ Submodule.span ℂ t := by rw [hspan_t]; trivial
      induction hmem using Submodule.span_induction with
      | mem χ' hχ' =>
        have hmem_s : g ⟨χ', hχ'⟩ ∈ Finset.univ.image g :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hval := hw (g ⟨χ', hχ'⟩) hmem_s
        have := congrArg (fun k : Module.Dual ℂ W => k w) (hg ⟨χ', hχ'⟩)
        simpa [f] using this.symm.trans hval
      | zero => simp
      | add ψ₁ ψ₂ _ _ h₁ h₂ => simp [h₁, h₂]
      | smul c ψ' _ h₁ => simp [h₁]
    exact (Module.forall_dual_apply_eq_zero_iff ℂ w).mp hzero
