import New.Reduction.Data.PrincipalRaySplitting
import New.Reduction.Zeros.RayClassGenerators
import New.Reduction.Data.FixedRayLevelWindow

/-!
# One prime of degree one in a cyclotomic layer of the ray field forces complete splitting

The cyclotomic layer `J` of the ray class field `H` of a Galois, totally complex field `B` is
Galois over `ℚ`. That fact is not used. The consequence proved here is that one unramified prime of
`J` of degree one over `p` forces `p` to split completely in `J`.

* `New.exists_place_decompGroup_fixes_of_degree_one`: the per-place decomposition criterion.
* `New.localRay_locIdele_mem_principal_sup_of_decompGroup_le`,
  `New.localRay_exists_generator_of_decompGroup_le`: a prime of `B` whose decomposition group lies
  in the ray subgroup has a generator congruent to one.
* `New.splitsCompletely_rayCyclotomic_of_exists_degree_one`: the theorem.
-/

noncomputable section
open scoped Classical Topology Pointwise nonZeroDivisors
open NumberField Subgroup Valued FractionalIdeal IsDedekindDomain

namespace New

/-- Per-place decomposition criterion. If one prime `w` of `L` over `p` has norm `p` and is
unramified, then for any embedding `φ` of `L` in `Ω` there is a place of `Ω` over `p` (lying over
`w` through `φ`) whose decomposition group fixes `φ L` pointwise. -/
theorem exists_place_decompGroup_fixes_of_degree_one {L : Type} [Field L] [NumberField L] {p : ℕ}
    (hp : p.Prime) (φ : L →ₐ[ℚ] Ω) (w : FinPlace L) (hw : (p : 𝓞 L) ∈ w.asIdeal)
    (hq : w.q = p) (hsq : (p : 𝓞 L) ∉ w.asIdeal ^ 2) :
    ∃ A : ClosurePlace, A p < 1 ∧
      ∀ g : Gal(Ω/ℚ), g ∈ decompGroup Gal(Ω/ℚ) A → ∀ x : L, g (φ x) = φ x := by
  have : Fact p.Prime := ⟨hp⟩
  let E' : IntermediateField ℚ Ω := φ.fieldRange
  have : FiniteDimensional ℚ E' := (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finiteDimensional
  let U : Subgroup Gal(Ω/ℚ) := fixingSubgroup Gal(Ω/ℚ) (E' : Set Ω)
  have hU_open : Fact U.IsOpen := ⟨E'.fixingSubgroup_isOpen⟩
  let L' : IntermediateField ℚ Ω := fixedFieldOf U
  have hL'_eq : L' = E' := fixedFieldOf_fixingSubgroup E'
  let eEquiv : L ≃ₐ[ℚ] L' :=
    (AlgEquiv.ofInjectiveField φ).trans (IntermediateField.equivOfEq hL'_eq.symm)
  have : FiniteDimensional ℚ L' := eEquiv.toLinearEquiv.finiteDimensional
  have : NumberField L' := {}
  let ringEquiv : 𝓞 L ≃+* 𝓞 L' := NumberField.RingOfIntegers.mapRingEquiv eEquiv.toRingEquiv
  let w'Ideal : Ideal (𝓞 L') := w.asIdeal.comap ringEquiv.symm.toRingHom
  have hw'_ne_bot : w'Ideal ≠ ⊥ := by
    intro h_bot
    apply w.ne_bot
    have h_eq : w.asIdeal = w'Ideal.comap ringEquiv.toRingHom := by
      ext y
      simp [w'Ideal]
    rw [h_eq, h_bot]
    exact Ideal.comap_bot_of_injective ringEquiv.toRingHom ringEquiv.injective
  have hw'_prime : w'Ideal.IsPrime := Ideal.IsPrime.comap ringEquiv.symm.toRingHom
  let w' : FinPlace L' := ⟨w'Ideal, hw'_prime, hw'_ne_bot⟩
  have hp_mem' : (p : 𝓞 L') ∈ w'.asIdeal := by
    change ringEquiv.symm (p : 𝓞 L') ∈ w.asIdeal
    simpa using hw
  let A : ClosurePlace := placeOver w'
  have hw' : IsPlaceOver A w' := w'.isPlaceOver_placeOver
  have hA : A p < 1 := hw'.valuation_natCast_lt_one_iff.mpr hp_mem'
  have hA_rat : IsPlaceOver A (ratPlace hp) := isPlaceOver_ratPlace_of_valuation_lt_one hp hA
  have hw'_map : w.asIdeal.map ringEquiv.toRingHom = w'.asIdeal := by
    ext y
    change y ∈ Ideal.map ringEquiv.toRingHom w.asIdeal ↔ ringEquiv.symm y ∈ w.asIdeal
    constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ ringEquiv.surjective).1 hy
      simpa using ha
    · intro hy
      exact (Ideal.mem_map_iff_of_surjective _ ringEquiv.surjective).2 ⟨ringEquiv.symm y, hy, by simp⟩
  have hq_w' : w'.q = p := by
    have h_card : Nat.card (𝓞 L' ⧸ w'.asIdeal) = Nat.card (𝓞 L ⧸ w.asIdeal) :=
      (Nat.card_congr (Ideal.quotientEquiv w.asIdeal w'.asIdeal ringEquiv hw'_map.symm).toEquiv).symm
    rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply, h_card,
      ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact hq
  have hsq_w' : (p : 𝓞 L') ∉ w'.asIdeal ^ 2 := by
    intro h_in
    apply hsq
    have h_eq : w'.asIdeal ^ 2 = (w.asIdeal ^ 2).map ringEquiv.toRingHom := by
      rw [Ideal.map_pow, hw'_map]
    rw [h_eq] at h_in
    obtain ⟨y, hy, hy_eq⟩ := (Ideal.mem_map_iff_of_surjective _ ringEquiv.surjective).mp h_in
    have : y = (p : 𝓞 L) := ringEquiv.injective (by simpa using hy_eq)
    rwa [← this]
  have h_below : ratPlace hp = w'.below ℚ := hA_rat.unique hw'.isPlaceOver_below
  have : w'.asIdeal.LiesOver (ratPlace hp).asIdeal := by rw [h_below]; exact ⟨rfl⟩
  have hf_one : w'.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
    have h_pow : (ratPlace hp).q ^ w'.asIdeal.inertiaDeg (𝓞 ℚ) = w'.q :=
      Ideal.absNorm_pow_inertiaDeg (ratPlace hp).asIdeal w'.asIdeal
    rw [q_ratPlace hp, hq_w'] at h_pow
    exact Nat.pow_right_injective hp.one_lt (by simpa using h_pow)
  have he_one : w'.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
    have h_pos : 0 < w'.asIdeal.ramificationIdx (𝓞 ℚ) := w'.asIdeal.ramificationIdx_pos (𝓞 ℚ)
    have h_val : w'.intValuation (p : 𝓞 L') =
        WithZero.exp (-(w'.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ)) := by
      have h1 : w'.valuation L' (algebraMap ℚ L' (p : ℚ)) =
          ((ratPlace hp).valuation ℚ (p : ℚ)) ^ w'.asIdeal.ramificationIdx (𝓞 ℚ) := by
        simpa [h_below] using ((ratPlace hp).valuation_liesOver L' w' (p : ℚ)).symm
      rw [valuation_ratPlace hp, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one] at h1
      rw [← w'.valuation_of_algebraMap (K := L') (p : 𝓞 L')]
      simpa using h1
    have h_lt : w'.asIdeal.ramificationIdx (𝓞 ℚ) < 2 := by
      by_contra h_ge
      push Not at h_ge
      have h_le : w'.intValuation (p : 𝓞 L') ≤ WithZero.exp (-(2 : ℤ)) := by
        rw [h_val, WithZero.exp_le_exp]
        omega
      exact hsq_w' (Ideal.dvd_span_singleton.mp ((w'.intValuation_le_pow_iff_dvd (p : 𝓞 L') 2).mp h_le))
    omega
  have h_decomp_le : decompGroup Gal(Ω/ℚ) A ≤ U :=
    hA_rat.decompGroup_le_of_ramificationIdx_eq_one_of_inertiaDeg_eq_one U hw' he_one hf_one
  exact ⟨A, hA, fun g hg x ↦
    (_root_.mem_fixingSubgroup_iff Gal(Ω/ℚ)).mp (h_decomp_le hg) (φ x) ⟨x, rfl⟩⟩

/-- The idele of a local unit at a place whose decomposition group (at one place of `Ω` above it)
lies in the ray subgroup belongs to the product of principal ideles and ray units. -/
theorem localRay_locIdele_mem_principal_sup_of_decompGroup_le (B : Type) [Field B] [NumberField B]
    [Algebra B Ω] (q : ℕ) [NeZero q] {A : ClosurePlace} {w : FinPlace B} (hA : IsPlaceOver A w)
    (hD : decompGroup Gal(Ω/B) A ≤ (Subgroup.closure (localRayArtinLifts B q)).topologicalClosure)
    (u : (LocField w)ˣ) :
    locIdele w u ∈ principalIdele.range ⊔ finiteRayUnits B q := by
  let Γ := Gal(Ω/B)
  let U := (Subgroup.closure (localRayArtinLifts B q)).topologicalClosure
  let V := finiteRayUnits B q
  let D := principalIdele.range ⊔ V
  have hDo : IsOpen (D : Set (𝔸f B)ˣ) :=
    Subgroup.isOpen_mono le_sup_right (finiteRayUnits_isOpen B (NeZero.ne q))
  have : DiscreteTopology ((𝔸f B)ˣ ⧸ D) := QuotientGroup.discreteTopology hDo
  let f := QuotientGroup.mk' D
  obtain ⟨χ, _, hχ⟩ := exists_comp_artinMap Γ f QuotientGroup.continuous_mk
    (fun x _ ↦ (QuotientGroup.eq_one_iff _).mpr (mem_sup_left ⟨x,rfl⟩))
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (localArtin Γ A w u)
  have hart := hA.artinAt_eq_of_localArtin_eq hg.symm
  have hfix : g.val ∈ U := hD g.property
  rw [show U = _ from localRaySubgroup_eq_artin_preimage B (NeZero.ne q)] at hfix
  obtain ⟨a, ha, he⟩ := hfix
  have eq : f (locIdele w u) = f a :=
    (hχ _ g.val ((artinMap_locIdele w u).trans hart)).symm.trans (hχ _ _ he)
  exact (QuotientGroup.eq_one_iff _).mp (eq.trans ((QuotientGroup.eq_one_iff _).mpr (mem_sup_right ha)))

/-- A prime of `B` away from the modulus whose decomposition group (at one place of `Ω` above it)
lies in the ray subgroup has a generator congruent to one modulo the modulus. -/
theorem localRay_exists_generator_of_decompGroup_le (B : Type) [Field B] [NumberField B]
    [Algebra B Ω] (q : ℕ) [NeZero q] {A : ClosurePlace} {w : FinPlace B} (hA : IsPlaceOver A w)
    (hq : (q : 𝓞 B) ∉ w.asIdeal)
    (hD : decompGroup Gal(Ω/B) A ≤ (Subgroup.closure (localRayArtinLifts B q)).topologicalClosure) :
    ∃ β : 𝓞 B, Ideal.span {β} = w.asIdeal ∧ (q : 𝓞 B) ∣ β - 1 := by
  let z := locIdele w (uniformizer w)
  obtain ⟨_, ⟨x,rfl⟩, a, ha, he⟩ := mem_sup.mp
    (localRay_locIdele_mem_principal_sup_of_decompGroup_le B q hA hD (uniformizer w))
  have hz : principalIdele x = z * a⁻¹ := by rw [← show principalIdele x * a = z from he]; simp
  obtain ⟨d, _, hker, hloc, hpr⟩ := exists_idele_divisor_hom (K := B)
  have hu : a ∈ idelesUnitOff ∅ := mem_idelesUnitOff.mpr fun t _ ↦ (ha t).1
  have hda : d a = 1 := MonoidHom.mem_ker.mp (hker.symm ▸ hu)
  have hfrac : spanSingleton (𝓞 B)⁰ (x : B) = (w.asIdeal : FractionalIdeal (𝓞 B)⁰ B) := by
    have h := congrArg d hz
    rw [map_mul, map_inv, hda, inv_one, mul_one, hpr, hloc] at h
    exact toPrincipalIdeal_eq_iff.mp h
  obtain ⟨β, _, hβ⟩ := (mem_coeIdeal _).mp (hfrac ▸ mem_spanSingleton_self (𝓞 B)⁰ (x:B))
  have hI : Ideal.span {β} = w.asIdeal := by
    apply coeIdeal_injective' (P := B) (le_refl (𝓞 B)⁰)
    change ((Ideal.span {β} : Ideal (𝓞 B)) : FractionalIdeal (𝓞 B)⁰ B) = _
    rw [coeIdeal_span_singleton, hβ]
    exact hfrac
  refine ⟨β, hI, ?_⟩
  have hc : (x.val - 1) / q ∈ (algebraMap (𝓞 B) B).range := by
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro t
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (by simp [NeZero.ne q]))]
    by_cases ht : t = w
    · subst t
      have hqw : w.valuation B (q:B) = 1 := by
        simpa only [map_natCast] using (w.valuation_eq_one_iff_notMem (K := B)).mpr hq
      rw [hqw, ← hβ]
      exact (w.valuation B).map_sub _ _ |>.trans (max_le (w.valuation_le_one β) (le_of_eq (map_one _)))
    · have hlocal : algebraMap B (LocField t) x.val = a⁻¹.val t := by
        have e := congrArg (fun b : (𝔸f B)ˣ ↦ b.val t) hz
        change algebraMap B (LocField t) x.val = (locIdele w (uniformizer w)).val t * (a⁻¹).val t at e
        simpa only [locIdele_apply_of_ne ht, one_mul] using e
      rw [← v_algebraMap_eq_valuation, ← v_algebraMap_eq_valuation, map_sub, map_one,
        map_natCast, hlocal]
      exact ((finiteRayUnits B q).inv_mem ha t).2
  obtain ⟨b, hb⟩ := hc
  refine ⟨b, Subtype.ext ?_⟩
  change (β : B) - 1 = q * (b:B)
  rw [show (β:B) = x.val from hβ, show (b:B) = _ from hb]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne q)]

/-- One unramified prime of degree one over `p` in the cyclotomic layer of the ray field of a
Galois, totally complex field forces `p` to split completely there. -/
theorem splitsCompletely_rayCyclotomic_of_exists_degree_one (B : Type) [Field B] [NumberField B]
    [IsGalois ℚ B] [NumberField.IsTotallyComplex B] [Algebra B Ω]
    (q : ℕ) [NeZero q] (M : ℕ) [NeZero M] {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) (hpM : ¬ p ∣ M)
    (h : ∃ w : FinPlace (CyclotomicField M (localRayFixedField B q)),
      (p : 𝓞 (CyclotomicField M (localRayFixedField B q))) ∈ w.asIdeal ∧ w.q = p ∧
        (p : 𝓞 (CyclotomicField M (localRayFixedField B q))) ∉ w.asIdeal ^ 2) :
    SplitsCompletely (CyclotomicField M (localRayFixedField B q)) p := by
  obtain ⟨w, hw, hwq, hw2⟩ := h
  let H := localRayFixedField B q
  let J := CyclotomicField M H
  let U := (Subgroup.closure (localRayArtinLifts B q)).topologicalClosure
  let φ₀ : J →ₐ[H] Ω := IsAlgClosed.lift
  let φ : J →ₐ[ℚ] Ω := φ₀.toRingHom.toRatAlgHom
  obtain ⟨A, hA, hfix⟩ := exists_place_decompGroup_fixes_of_degree_one hp φ w hw hwq hw2
  have hA_rat : IsPlaceOver A (ratPlace hp) := isPlaceOver_ratPlace_of_valuation_lt_one hp hA
  have hfixH : ∀ g : Gal(Ω/ℚ), g ∈ decompGroup Gal(Ω/ℚ) A → ∀ x : H, g (x : Ω) = x := by
    intro g hg x
    have h1 := hfix g hg (algebraMap H J x)
    have e : φ (algebraMap H J x) = (x : Ω) := φ₀.commutes x
    rwa [e] at h1
  have hfixB : ∀ g : Gal(Ω/ℚ), g ∈ decompGroup Gal(Ω/ℚ) A →
      ∀ b : B, g (algebraMap B Ω b) = algebraMap B Ω b :=
    fun g hg b ↦ hfixH g hg (algebraMap B H b)
  -- `p` splits completely in the Galois field `B`
  have hB : SplitsCompletely B p := by
    refine (splitsCompletely_iff_decompGroup_fixes hp).2 fun A' hA' ψ g hg x ↦ ?_
    have hA'_rat : IsPlaceOver A' (ratPlace hp) := isPlaceOver_ratPlace_of_valuation_lt_one hp hA'
    obtain ⟨σ, hσ⟩ := hA_rat.exists_smul Gal(Ω/ℚ) hA'_rat
    let ι : B →ₐ[ℚ] Ω := IsScalarTower.toAlgHom ℚ B Ω
    obtain ⟨τ, hτ⟩ := exists_gal_comp_eq ι.toRingHom ψ.toRingHom
    let ρ : Gal(Ω/ℚ) := σ⁻¹ * τ
    have hρ : algebraMap B Ω (ρ.toAlgHom.restrictNormal B x) = ρ (algebraMap B Ω x) :=
      AlgHom.restrictNormal_commutes ρ.toAlgHom B x
    have hg' : σ⁻¹ * g * σ ∈ decompGroup Gal(Ω/ℚ) A := by
      subst hσ
      simpa using conj_mem_decompGroup_smul (g := σ⁻¹) hg
    have h1 := hfixB _ hg' (ρ.toAlgHom.restrictNormal B x)
    rw [hρ] at h1
    have hτx : τ (algebraMap B Ω x) = ψ x := hτ x
    rw [← hτx]
    have h2 := congrArg σ h1
    simpa [ρ, AlgEquiv.mul_apply] using h2
  -- the prime of `B` under `A` has a generator congruent to one
  obtain ⟨v, hv, -⟩ := hA_rat.exists_above (L := B)
  have hpv : (p : 𝓞 B) ∈ v.asIdeal := hv.valuation_natCast_lt_one_iff.mp hA
  have hqv : (q : 𝓞 B) ∉ v.asIdeal := fun hmem ↦
    v.isPrime.notMem_of_isCoprime_of_mem (hp.coprime_iff_not_dvd.mpr hpq).cast hpv hmem
  have hDU : decompGroup Gal(Ω/B) A ≤ U := by
    intro γ hγ
    have : Fact (IsClosed (U : Set Gal(Ω/B))) := ⟨isClosed_closure⟩
    apply (fixingSubgroup_fixedFieldOf U).le
    intro x
    exact hfixH (γ.restrictScalars ℚ) hγ x
  obtain ⟨β, hβ, hc⟩ := localRay_exists_generator_of_decompGroup_le B q hv hqv hDU
  -- Galois conjugation carries the generator to every prime over `p`
  have hgen : ∀ w' : FinPlace B, (p : 𝓞 B) ∈ w'.asIdeal →
      ∃ β' : 𝓞 B, Ideal.span {β'} = w'.asIdeal ∧ (q : 𝓞 B) ∣ β' - 1 := by
    intro w' hw'
    obtain ⟨σ, hσ⟩ := exists_map_eq_of_mem_finPlacesAbove B hp hpv hw'
    set e : 𝓞 B ≃+* 𝓞 B := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv with he
    have hmap : (Ideal.span {β}).map e = Ideal.span {e β} := by
      rw [Ideal.map_span, Set.image_singleton]
    refine ⟨e β, ?_, ?_⟩
    · rw [← hσ, ← hβ]
      exact hmap.symm
    · obtain ⟨c, hc⟩ := hc
      refine ⟨e c, ?_⟩
      have h3 := congrArg e hc
      simpa using h3
  have hH : SplitsCompletely H p := localRay_splitsCompletely_of_generators B q hp hB hpq hgen
  -- the Frobenius at `A` fixes a primitive root of unity
  have hnv : A M = 1 := hA_rat.valuation_natCast_eq_one_iff.mpr
    ((ratPlace hp).isPrime.notMem_of_isCoprime_of_mem (hp.coprime_iff_not_dvd.mpr hpM).cast
      (hA_rat.valuation_natCast_lt_one_iff.mp hA))
  obtain ⟨g, hg⟩ := hA_rat.exists_isFrob Gal(Ω/ℚ)
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta M H J) M :=
    IsCyclotomicExtension.zeta_spec M H J
  have hfixζ := hfix g hg.mem_decompGroup (IsCyclotomicExtension.zeta M H J)
  have hcc := cyclotomicCharMod_eq_of_isPrimitiveRoot (hζ.map_of_injective φ.injective)
    (g := g) (a := 1) (by
      change g (φ (IsCyclotomicExtension.zeta M H J)) = (φ (IsCyclotomicExtension.zeta M H J)) ^ 1
      simpa using hfixζ)
  have hker : g ∈ (cyclotomicCharMod Ω M).ker := Units.ext (by simpa using hcc)
  have hmod : p ≡ 1 [MOD M] := by
    simpa [q_ratPlace] using (hg.mem_ker_cyclotomicCharMod_iff hnv).mp hker
  exact (levelPrime_splits_cyclotomic_iff H hp hpM).2
    ⟨hH, (Nat.modEq_iff_dvd' hp.one_le).mp hmod.symm⟩

end New
