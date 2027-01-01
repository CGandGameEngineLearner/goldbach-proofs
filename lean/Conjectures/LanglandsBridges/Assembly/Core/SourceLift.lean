import Mathlib

theorem Conjectures.LanglandsBridges.DanusCompactRestrictionLift : (by
  classical
  exact
    ∀ (K V W : Type) [Group K] [TopologicalSpace K] [CompactSpace K]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
      (R : V →ₗ[ℂ] W) (L : Submodule ℂ V) (v : V),
      v ∈ L → (∀ k x, x ∈ L → ρ k x ∈ L) →
      IsLocallyConstant (fun k => ρ k v) →
      (∀ k x, R (ρ k x) = τ k (R x)) → (∀ k, τ k (R v) = R v) →
      ∃ u ∈ L, R u = R v ∧ (∀ k, ρ k u = u) ∧
        u ∈ Submodule.span ℂ (Set.range (fun k => ρ k v))) := by
  intro K V W _ _ _ _ _ _ _ ρ τ R L v hv hL hlc hR hτ
  classical
  have hfin := hlc.range_finite
  let O := hfin.toFinset
  have hO : ∀ x, x ∈ O ↔ ∃ k, ρ k v = x := fun x => hfin.mem_toFinset
  have hmul : ∀ (g h : K) (x : V), ρ (g * h) x = ρ g (ρ h x) := by
    intro g h x; rw [map_mul]; rfl
  have hne : O.Nonempty := ⟨v, (hO v).2 ⟨1, by simp⟩⟩
  have hc : (O.card : ℂ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  let u := (O.card : ℂ)⁻¹ • ∑ x ∈ O, x
  refine ⟨u, L.smul_mem _ (L.sum_mem fun x hx => ?_), ?_, fun k => ?_,
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x hx => Submodule.subset_span ((hO x).1 hx))⟩
  · obtain ⟨k, rfl⟩ := (hO x).1 hx; exact hL k v hv
  · have : ∀ x ∈ O, R x = R v := fun x hx => by
      obtain ⟨k, rfl⟩ := (hO x).1 hx; rw [hR, hτ]
    simp only [u, map_smul, map_sum]
    rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · simp only [u, map_smul, map_sum]
    congr 1
    refine Finset.sum_nbij' (ρ k) (ρ k⁻¹) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => ?_)
      (fun x _ => ?_) (fun _ _ => rfl)
    · obtain ⟨g, rfl⟩ := (hO x).1 hx; exact (hO _).2 ⟨k * g, hmul _ _ _⟩
    · obtain ⟨g, rfl⟩ := (hO x).1 hx; exact (hO _).2 ⟨k⁻¹ * g, hmul _ _ _⟩
    · rw [← hmul]; simp
    · rw [← hmul]; simp
