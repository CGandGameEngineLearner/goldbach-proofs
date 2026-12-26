import Mathlib

/-
Manuscript correspondence (volume 2, Γ1; EDGE-Public
`papers/function-field-ramanujan-and-reciprocity/02-local-parameters/paper.md#L684`):
at a finite level, for an equivariant surjection `p : V →ₗ[ℂ] W` of `G`-modules
(`p (ρ g v) = σ g (p v)`) and any `χ`-eigenvector `w` in `W`, the twisted average of a
preimage `v₀` of `w` is a `χ`-eigenvector lifting `w`:
`v = |G|⁻¹ • ∑ g, (χ g)⁻¹ • ρ g v₀` satisfies `p v = w` and `ρ g v = (χ g) • v`.
(Equivalently, `v` is the `TwistedProjector`-image of `v₀`.)
This serves volume 4, C3 (generic pointwise temperedness of the function-field family).
-/

theorem Conjectures.GeneralizedRamanujan.TwistedExactImage : (by
  classical
  exact ∀ (G : Type) [Group G] [Fintype G] (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (ρ : G →* Module.End ℂ V) (σ : G →* Module.End ℂ W) (χ : G →* ℂˣ) (p : V →ₗ[ℂ] W), Function.Surjective p → (∀ g v, p (ρ g v)=σ g (p v)) → ∀ w, (∀ g, σ g w=(χ g:ℂ) • w) → ∃ v, p v=w ∧ ∀ g, ρ g v=(χ g:ℂ) • v) := by
  classical
  intro G _ _ V W _ _ _ _ ρ σ χ p hp hcomm w hw
  obtain ⟨v0, hv0⟩ := hp w
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set S : V := ∑ g : G, ((χ g : ℂ)⁻¹) • ρ g v0 with hS
  refine ⟨(Fintype.card G : ℂ)⁻¹ • S, ?_, ?_⟩
  · rw [map_smul]
    have h1 : p S = (Fintype.card G : ℂ) • w := by
      rw [hS, map_sum]
      have h2 : ∀ g : G, p (((χ g : ℂ)⁻¹) • ρ g v0) = w := by
        intro g
        rw [map_smul]
        have hg : p (ρ g v0) = (χ g : ℂ) • w := by rw [hcomm g v0, hv0, hw g]
        rw [hg, smul_smul, inv_mul_cancel₀ (Units.ne_zero (χ g)), one_smul]
      rw [Finset.sum_congr rfl (fun g _ => h2 g)]
      rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul ℂ]
    rw [h1, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · intro h
    have hkey : ρ h S = (χ h : ℂ) • S := by
      rw [hS, map_sum, Finset.smul_sum]
      have hterm : ∀ g : G,
          ρ h (((χ g : ℂ)⁻¹) • ρ g v0) = ((χ g : ℂ)⁻¹) • ρ (h * g) v0 := by
        intro g
        rw [map_smul]
        congr 1
        rw [map_mul ρ h g, mul_apply_eq_comp]
      rw [Finset.sum_congr rfl (fun g _ => hterm g)]
      have hshift : (∑ g : G, ((χ g : ℂ)⁻¹) • ρ (h * g) v0)
          = ∑ x : G, ((χ (h⁻¹ * x) : ℂ)⁻¹) • ρ x v0 := by
        rw [← Function.Bijective.sum_comp (Group.mulLeft_bijective h)
            (fun x : G => ((χ (h⁻¹ * x) : ℂ)⁻¹) • ρ x v0)]
        apply Finset.sum_congr rfl
        intro g _
        simp
      rw [hshift]
      apply Finset.sum_congr rfl
      intro x _
      rw [smul_smul]
      congr 1
      have h1 : (χ (h⁻¹ * x) : ℂˣ) = (χ h)⁻¹ * χ x := by
        rw [map_mul, map_inv]
      have h2 : (χ (h⁻¹ * x) : ℂ) = ((χ h : ℂ))⁻¹ * (χ x : ℂ) := by
        calc (χ (h⁻¹ * x) : ℂ) = (((χ h)⁻¹ * χ x : ℂˣ) : ℂ) := by rw [h1]
          _ = ((χ h : ℂ))⁻¹ * (χ x : ℂ) := by simp
      rw [h2, mul_inv, inv_inv]
    calc ρ h ((Fintype.card G : ℂ)⁻¹ • S) = (Fintype.card G : ℂ)⁻¹ • ρ h S := by rw [map_smul]
      _ = (Fintype.card G : ℂ)⁻¹ • ((χ h : ℂ) • S) := by rw [hkey]
      _ = (χ h : ℂ) • ((Fintype.card G : ℂ)⁻¹ • S) := by rw [smul_smul, smul_smul, mul_comm]
