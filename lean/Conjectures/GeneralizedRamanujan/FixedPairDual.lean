import Mathlib

/- Volume IV, C3, line 43. Average a detecting argument over the finite group,
then apply nondegeneracy to the restriction in both variables. -/

private lemma fixed_separation {G : Type} [Group G] [Fintype G]
    {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (ρ : G →* Module.End ℚ V) (σ : G →* Module.End ℚ W)
    (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ)
    (h : ∀ g x y, B (ρ g x) (σ g y) = B x y)
    (nd : ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0)
    (U : Submodule ℚ V) (Z : Submodule ℚ W)
    (hu : ∀ x, x ∈ U ↔ ∀ g, ρ g x = x) (hz : ∀ y, y ∈ Z ↔ ∀ g, σ g y = y) :
    Function.Injective (B.compl₁₂ U.subtype Z.subtype) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  have hx0 : (x:V) ≠ 0 := fun e => hn (Subtype.ext e)
  obtain ⟨y,hy⟩ := nd x hx0
  have hm : (∑ g : G, σ g y) ∈ Z := by
    apply (hz _).mpr
    intro a
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun g => by
      simp only [Equiv.coe_mulLeft, map_mul, Module.End.mul_apply])
  have hzero : B x (∑ g : G, σ g y) = 0 := LinearMap.congr_fun hx ⟨_,hm⟩
  have hv (g : G) : B x (σ g y) = B x y := by
    simpa only [(hu _).mp x.property g] using h g x y
  rw [map_sum] at hzero
  simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hzero
  exact (mul_ne_zero (by positivity : (Fintype.card G : ℚ) ≠ 0) hy) hzero

theorem Conjectures.GeneralizedRamanujan.FixedPairDual : (by
  classical
  exact ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℚ V] (ρ : G →* Module.End ℚ V) (W : Type) [AddCommGroup W] [Module ℚ W] (σ : G →* Module.End ℚ W) (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ), (∀ g x y, B (ρ g x) (σ g y)=B x y) → ∀ [FiniteDimensional ℚ V] [FiniteDimensional ℚ W], (∀ x, x ≠ 0 → ∃ y, B x y ≠ 0) → (∀ y, y ≠ 0 → ∃ x, B x y ≠ 0) → ∀ (U : Submodule ℚ V) (Z : Submodule ℚ W), (∀ x, (x ∈ U ↔ ∀ g, ρ g x=x)) → (∀ y, (y ∈ Z ↔ ∀ g, σ g y=y)) → ∃ e : U ≃ₗ[ℚ] Module.Dual ℚ Z, ∀ x y, e x y=B x y) := by
  classical
  intro G _ _ V _ _ ρ W _ _ σ B h _ _ hx hy U Z hu hz
  let P := B.compl₁₂ U.subtype Z.subtype
  have hP : Function.Injective P := fixed_separation ρ σ B h hx U Z hu hz
  have hQ : Function.Injective P.flip :=
    fixed_separation σ ρ B.flip (fun g y x => h g x y) hy Z U hz hu
  letI : P.IsPerfPair := LinearMap.IsPerfPair.of_injective hP hQ
  exact ⟨P.toPerfPair, fun _ _ => rfl⟩
