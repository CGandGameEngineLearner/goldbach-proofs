import New.Congruences.BrumerStark.HilbertCyclotomicReciprocity
import New.Congruences.BrumerStark.HilbertLocalCharacter

/-! # Rank-one realization from the inertia weights above p

A locally cyclotomic Galois character is corrected by a p-adic weight for
each embedding. The corrected finite-idele character has open kernel.
Squaring kills principal-idele signs, so its inverse square gives a native
algebraic Hecke character on every number field, including totally real fields.
The inverse accounts for the geometric normalization of the Artin map.
-/

noncomputable section

open New NumberField Subgroup Finset
open scoped NumberField

namespace ERH.DKRibet

set_option maxHeartbeats 100000

theorem hilbert_rank_one_realization {F : Type} [Field F] [NumberField F] [Algebra F Ω] {p : ℕ} [Fact p.Prime]
    (ι : PadicAlgCl p →+* ℂ) (δ : Gal(Ω/F) →* (PadicAlgCl p)ˣ) (hδ : Continuous δ)
    (localWeights : ∀ v : FinPlace F, (p : 𝓞 F) ∈ v.asIdeal → ∃ (m : ℤ) (e : ℕ), 0 < e ∧
      ∀ g ∈ inertiaGroup Gal(Ω/F) (placeOver v), (δ g / cyclotomicCharIn (PadicAlgCl p) Ω p g ^ m) ^ e = 1) :
    ∃ (θ : AlgHeckeChar F) (S : Finset (FinPlace F)), (∀ σ, Even (θ.infinityType σ)) ∧
      ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g →
        ι (δ g : PadicAlgCl p) ^ 2 = (θ.character (locIdele v (uniformizer v)) : ℂ) := by
  classical
  let _ : EmbeddedNumberField F := {}
  let ε := cyclotomicCharIn (Γ := Gal(Ω/F)) (PadicAlgCl p) Ω p
  have weights (v : FinPlace F) : ∃ (m : ℤ) (e : ℕ), 0 < e ∧ ((p : 𝓞 F) ∈ v.asIdeal →
      ∀ g ∈ inertiaGroup Gal(Ω/F) (placeOver v), (δ g / ε g ^ m) ^ e = 1) := by
    by_cases hv : (p : 𝓞 F) ∈ v.asIdeal
    · obtain ⟨m, e, h, H⟩ := localWeights v hv
      exact ⟨m, e, h, fun _ ↦ H⟩
    · exact ⟨0, 1, one_pos, fun h ↦ (hv h).elim⟩
  choose a e he ha using weights
  let G := Gal(Ω/F)
  let ab : TopologicalAbelianization G →* (PadicAlgCl p)ˣ :=
    QuotientGroup.lift (commutator G).topologicalClosure δ
      (closure_minimal (Group.Abelianization.commutator_le_ker δ) (isClosed_singleton.preimage hδ))
  have hab : Continuous ab := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hδ
  let w (σ : F →+* PadicAlgCl p) := a (placeOfEmb σ)
  let P := hilbertIdelicWeights w
  let Q := (ab.comp (artinMap (K := F) G)) / P
  have hQ : Continuous Q := (hab.comp continuous_artinMap).div' (continuous_hilbertIdelicWeights w)
  have hker : Q.ker.IsOpen := hilbert_idelic_character_open_kernel Q hQ (by
    intro v hv u hu
    obtain ⟨t, ht, htArt⟩ := v.isPlaceOver_placeOver.exists_mem_inertiaGroup_localArtin_eq (Γ := G) hu
    have hArt := v.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq htArt
    have hcyc := hilbert_cyclotomic_on_local_units (p := p) _ v.isPlaceOver_placeOver u hu t htArt
    have hP : P (locIdele v u) ^ 2 = (ε t ^ a v) ^ 2 := by
      rw [hilbertIdelicWeights_on_local, ← zpow_natCast, zpow_comm, zpow_natCast, ← hcyc,
        ← zpow_natCast, zpow_comm, zpow_natCast]
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * e v, Nat.mul_pos (by decide) (he v), ?_⟩
    change (ab (artinMap G (locIdele v u)) / P (locIdele v u)) ^ (2 * e v) = 1
    rw [artinMap_locIdele, hArt, pow_mul, div_pow, hP, ← div_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    exact (congrArg (· ^ 2) (ha v hv t ht)).trans (one_pow _))
  let post (σ : F →+* PadicAlgCl p) := ι.comp σ
  have hinj : Function.Injective post := fun _ _ h ↦ RingHom.ext fun x ↦ ι.injective (DFunLike.congr_fun h x)
  have hcard : Fintype.card (F →+* PadicAlgCl p) = Fintype.card (F →+* ℂ) := by
    rw [Embeddings.card, Embeddings.card]
  let j : (F →+* PadicAlgCl p) ≃ (F →+* ℂ) := Equiv.ofBijective post ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)
  let chi := (Units.map ι.toMonoidHom).comp (Q⁻¹ ^ 2)
  let θ : AlgHeckeChar F := ⟨(chi, Multiplicative.ofAdd fun σ ↦ -(2 * w (j.symm σ))), by
    refine ⟨Subgroup.isOpen_mono (H₁ := Q.ker) (fun y hy ↦ ?_) hker, fun y ↦ ?_⟩
    · simp [chi, MonoidHom.mem_ker.mp hy]
    · have art : artinMap G (principalIdele y) ^ 2 = 1 := by
        rw [← map_pow, ← map_pow]
        apply artinMap_principalIdele_eq_one_of_isTotallyPositive
        intro φ
        simpa using sq_pos_of_ne_zero ((map_ne_zero φ).mpr y.ne_zero)
      have hab1 : ab (artinMap G (principalIdele y)) ^ 2 = 1 := by rw [← map_pow, art, map_one]
      have heval : chi (principalIdele y) = Units.map ι.toMonoidHom (P (principalIdele y) ^ 2) := by
        change Units.map ι.toMonoidHom ((ab (artinMap G (principalIdele y)) / P (principalIdele y))⁻¹ ^ 2) = _
        rw [inv_div, div_pow, hab1, div_one]
      rw [heval, Units.coe_map, Units.val_pow_eq_pow_val, hilbertIdelicWeights_on_principal, map_pow, map_prod, ← Finset.prod_pow]
      rw [← j.prod_comp]
      refine Finset.prod_congr rfl fun σ _ ↦ ?_
      simp [j, post, neg_neg, map_zpow₀, zpow_mul, mul_comm]⟩
  let S := (finite_natCast_mem (K := F) p).toFinset ∪ (Filter.eventually_cofinite.mp (eventually_unramified θ.character θ.property.1)).toFinset
  refine ⟨θ, S, fun σ ↦ ⟨-(w (j.symm σ)), by change -(2 * _) = _; ring⟩, ?_⟩
  intro v hv A hA t ht
  have hp : (p : 𝓞 F) ∉ v.asIdeal := fun h ↦ hv (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr h))
  have unr : ∀ u : (LocField v)ˣ, Valued.v u.val = 1 → θ.character (locIdele v u) = 1 := by
    by_contra h
    exact hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h))
  obtain ⟨z, hz, hzArt⟩ := hA.exists_localArtin_eq_of_isFrob (g := t⁻¹) (by simpa using ht)
  have eπ : θ.character (locIdele v z) = θ.character (locIdele v (uniformizer v)) := by
    apply div_eq_one.mp
    rw [← map_div, ← map_div]
    apply unr
    simp [hz, v_uniformizer]
  rw [← eπ]
  change _ = ι (((ab (artinMap G (locIdele v z)) / P (locIdele v z))⁻¹ ^ 2 : (PadicAlgCl p)ˣ) : PadicAlgCl p)
  rw [artinMap_locIdele, hA.artinAt_eq_of_localArtin_eq hzArt, hilbertIdelicWeights_away _ hp, div_one]
  change _ = ι (((δ t⁻¹)⁻¹ ^ 2 : (PadicAlgCl p)ˣ) : PadicAlgCl p)
  simp

end ERH.DKRibet
