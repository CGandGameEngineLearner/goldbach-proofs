import Mathlib

theorem Conjectures.LanglandsBridges.BridgeV3NonzeroFiberAllHeckeRelations : (by
  classical
  exact
    ∀ (R M G : Type) [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
      (F : G → M) (ε : R →ₐ[ℂ] ℂ),
    (Submodule.span R (Set.range F)).FG →
    (∀ r : R, (∀ g, r • F g = 0) → r = 0) →
    ∃ f : G → ℂ, f ≠ 0 ∧
      (∀ x y, F x = F y → f x = f y) ∧
      (∀ (n : ℕ) (b : Fin n → G) (x : G) (q : R),
        (∑ i, F (b i)) = q • F x → (∑ i, f (b i)) = ε q * f x) ∧
      ∀ (I : Type) (s : Finset I) (a : I → R) (b : I → G),
        (∑ i ∈ s, a i • F (b i)) = 0 → (∑ i ∈ s, ε (a i) * f (b i)) = 0) := by
  classical
  intro R M G _ _ _ _ F ε hfg hfaith
  letI : Module ℂ M := Module.compHom M (algebraMap ℂ R)
  have hsm : ∀ (c : ℂ) (m : M), c • m = algebraMap ℂ R c • m := fun c m => rfl
  haveI : IsScalarTower ℂ R M := ⟨fun c r m => by rw [hsm, Algebra.smul_def, mul_smul]⟩
  let I : Ideal R := RingHom.ker ε
  let W : Submodule R M := Submodule.span R (Set.range F)
  have hex : ∃ g, F g ∉ I • W := by
    by_contra hcon
    push Not at hcon
    have hle : W ≤ I • W := by
      apply Submodule.span_le.2
      rintro _ ⟨g, rfl⟩
      exact hcon g
    obtain ⟨r, hr1, hr2⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I W hfg hle
    have hr0 : r = 0 := hfaith r fun g => hr2 _ (Submodule.subset_span ⟨g, rfl⟩)
    have h : ε (r - 1) = 0 := hr1
    rw [hr0, zero_sub, map_neg, map_one] at h
    exact one_ne_zero (neg_eq_zero.1 h)
  obtain ⟨g, hg⟩ := hex
  have hg' : F g ∉ (I • W).restrictScalars ℂ := hg
  obtain ⟨φ, hφ1, hφ2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hg' inferInstance
  have hφ0 : ∀ m ∈ I • W, φ m = 0 := by
    intro m hm
    have h : φ m ∈ ((I • W).restrictScalars ℂ).map φ := ⟨m, hm, rfl⟩
    rw [hφ2] at h
    exact h
  have hφ : ∀ (r : R) (x : G), φ (r • F x) = ε r * φ (F x) := by
    intro r x
    have h1 : (r - algebraMap ℂ R (ε r)) • F x ∈ I • W := by
      apply Submodule.smul_mem_smul
      · change ε (r - algebraMap ℂ R (ε r)) = 0
        rw [map_sub, AlgHom.commutes]
        exact sub_self _
      · exact Submodule.subset_span ⟨x, rfl⟩
    have h2 := hφ0 _ h1
    rw [sub_smul, map_sub, ← hsm, φ.map_smul (ε r), smul_eq_mul] at h2
    exact sub_eq_zero.1 h2
  refine ⟨fun x => φ (F x), ?_, ?_, ?_, ?_⟩
  · intro h
    exact hφ1 (congrFun h g)
  · intro x y h
    change φ (F x) = φ (F y)
    rw [h]
  · intro n b x q h
    change ∑ i, φ (F (b i)) = ε q * φ (F x)
    rw [← map_sum, h, hφ]
  · intro J s a b h
    change ∑ i ∈ s, ε (a i) * φ (F (b i)) = 0
    rw [← Finset.sum_congr rfl (fun i _ => hφ (a i) (b i)), ← map_sum, h, map_zero]
