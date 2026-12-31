import Mathlib

theorem rf_disc {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] (H : AddSubgroup G) (U : Set G) (hU : IsOpen U) (h0 : (0 : G) ∈ U)
    (h : ∀ x ∈ H, x ∈ U → x = 0) :
    IsClosed (H : Set G) ∧ IsDiscrete (H : Set G) ∧
      ∀ C : Set G, IsCompact C → ((H : Set G) ∩ C).Finite := by
  have hd : DiscreteTopology H := by
    apply discreteTopology_of_isOpen_singleton_zero
    have : ({0} : Set H) = Subtype.val ⁻¹' U := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro rfl; exact h0
      · intro hx; exact Subtype.ext (h x.1 x.2 hx)
    rw [this]; exact hU.preimage continuous_subtype_val
  have hc : IsClosed (H : Set G) := AddSubgroup.isClosed_of_discrete
  have hD : IsDiscrete (H : Set G) := ⟨hd⟩
  exact ⟨hc, hD, fun C hC => (hC.inter_left hc).finite (hD.mono Set.inter_subset_left)⟩

open Classical in
theorem rf_main {F R : Type} [Field F] [CommRing R] [TopologicalSpace R]
    [IsTopologicalAddGroup R] [T2Space R] (d : F →+* R) (U : Set R) (hU : IsOpen U)
    (h0 : (0 : R) ∈ U) (h : ∀ x, d x ∈ U → x = 0) :
    IsClosed (Set.range d) ∧ IsDiscrete (Set.range d) ∧
      ∀ (J : Type) [Fintype J],
        let S := Set.range (fun x : J → F => fun j => d (x j))
        IsClosed S ∧ IsDiscrete S ∧
        (∀ C : Set (J → R), IsCompact C → (S ∩ C).Finite) ∧
        ∀ (G : Type) [Group G] (Γ : Subgroup G) (ρ : Representation R G (J → R))
          (v : J → F),
          (∀ g ∈ Γ, ∀ j k, ρ g (Pi.single k (1 : R)) j ∈ Set.range d) →
          ∀ g ∈ Γ, ρ g (fun j => d (v j)) ∈ S := by
  classical
  have a1 := rf_disc d.toAddMonoidHom.range U hU h0 (by
    rintro _ ⟨x, rfl⟩ hx
    have := h x hx
    subst this; exact map_zero d)
  refine ⟨a1.1, a1.2.1, ?_⟩
  intro J _ S
  have a2 := rf_disc (d.toAddMonoidHom.compLeft J).range (Set.univ.pi fun _ => U)
    (isOpen_set_pi Set.finite_univ fun _ _ => hU) (fun _ _ => h0) (by
      rintro _ ⟨x, rfl⟩ hx
      funext j
      have := h (x j) (hx j trivial)
      show d (x j) = 0
      rw [this, map_zero])
  refine ⟨a2.1, a2.2.1, a2.2.2, ?_⟩
  intro G _ Γ ρ v hρ g hg
  choose y hy using hρ g hg
  refine ⟨fun j => ∑ k, v k * y j k, ?_⟩
  have e : (fun j => d (v j)) = ∑ k, d (v k) • (Pi.single k (1 : R) : J → R) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e, map_sum]
  funext j
  rw [Finset.sum_apply]
  show d (∑ k, v k * y j k) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, hy]

theorem Conjectures.LanglandsBridges.BridgeV1AdelicRationalFlagVectors : (by
  classical
  exact
    ∀ (I F : Type) [Nonempty I] [Field F] (K : I → Type) [∀ i, NormedField (K i)]
      (O : ∀ i, Subring (K i)) [Fact (∀ i, IsOpen (O i : Set (K i)))],
      (∀ i x, x ∈ O i ↔ ‖x‖ ≤ 1) →
      let A := RestrictedProduct K (fun i => (O i : Set (K i))) Filter.cofinite
      ∀ d : F →+* A,
      (∀ x : F, x ≠ 0 → ∃ s : Finset I, (∀ i ∉ s, ‖d x i‖ = 1) ∧
        (∏ i ∈ s, ‖d x i‖) = 1) →
      IsClosed (Set.range d) ∧ IsDiscrete (Set.range d) ∧
      ∀ (J : Type) [Fintype J],
        let S := Set.range (fun x : J → F => fun j => d (x j))
        IsClosed S ∧ IsDiscrete S ∧
        (∀ C : Set (J → A), IsCompact C → (S ∩ C).Finite) ∧
        ∀ (G : Type) [Group G] (Γ : Subgroup G) (ρ : Representation A G (J → A))
          (v : J → F),
          (∀ g ∈ Γ, ∀ j k, ρ g (Pi.single k (1 : A)) j ∈ Set.range d) →
          ∀ g ∈ Γ, ρ g (fun j => d (v j)) ∈ S) := by
  classical
  intro I F _ _ K _ O hop hO A d hd
  obtain ⟨i0⟩ := ‹Nonempty I›
  have : T2Space A :=
    T2Space.of_injective_continuous DFunLike.coe_injective RestrictedProduct.continuous_coe
  have hU : IsOpen ({a : A | ∀ i, a i ∈ (O i : Set (K i))} ∩ {a : A | ‖a i0‖ < 1}) := by
    refine IsOpen.inter (RestrictedProduct.isOpen_forall_mem hop.out) ?_
    exact isOpen_lt (continuous_norm.comp (RestrictedProduct.continuous_eval i0)) continuous_const
  refine rf_main d _ hU ⟨fun i => (O i).zero_mem, ?_⟩ ?_
  · show ‖(0 : K i0)‖ < 1
    rw [norm_zero]; exact one_pos
  · rintro x ⟨h1, h2⟩
    by_contra hx
    obtain ⟨s, hs, hp⟩ := hd x hx
    have h2' : ‖d x i0‖ < 1 := h2
    by_cases hi : i0 ∈ s
    · rw [← Finset.mul_prod_erase s _ hi] at hp
      have h3 : (∏ i ∈ s.erase i0, ‖d x i‖) ≤ 1 :=
        (Finset.prod_induction (fun i => ‖d x i‖) (fun r : ℝ => 0 ≤ r ∧ r ≤ 1)
          (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩)
          ⟨zero_le_one, le_refl _⟩
          (fun i _ => ⟨norm_nonneg _, (hO i _).1 (h1 i)⟩)).2
      have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (d x i0))
      linarith
    · linarith [hs i0 hi]
