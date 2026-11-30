import Lib.Shimura.AbelianScheme.CubePerfAndSeesaw

/-!
# Extending unit cocycles across the special fibre of a DVR model

Ports the DVR unit-cocycle extension theorem (`existsUnique_isUnit_appLE_eq`) natively into
`grh/src/Lib/Shimura/AbelianScheme/` using only Mathlib.

## Main result

* `New.CubePerf.DvrExt.existsUnique_isUnit_appLE_eq`: for a flat, locally of finite type morphism
  `f : H ⟶ Spec V` over a discrete valuation ring `V` with integral generic fibre `H_K` and
  integral special fibre `H_s`, and a section `e : Spec V ⟶ H`, any compatible family of units `r`
  on an open cover `{U_a ∩ H_K}` whose pullback along `e_K` extends to a unit along `e` extends
  uniquely to a compatible family of units on `{U_a}`.

## Next consumer

Consumed by `CubeDedekindUniqueness.lean` to prove Dedekind-base rigidified Picard uniqueness over
`Spec (𝓞 K)`, closing Route A of the cube/parallelogram law on the physical line bundle.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite IsLocalRing

namespace New.CubePerf.DvrExt

set_option backward.isDefEq.respectTransparency false

/-! ## Prime-element localization and DVR valuation lemmas -/

section PrimeElement

variable {R : Type*} [CommRing R] {π : R}

private lemma isPrime_span (hπ : Prime π) : (Ideal.span {π}).IsPrime :=
  (Ideal.span_singleton_prime hπ.ne_zero).2 hπ

private lemma mem_primeCompl_span [(Ideal.span {π}).IsPrime] {b : R} :
    b ∈ (Ideal.span {π}).primeCompl ↔ ¬ π ∣ b := by
  rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]

private lemma maximalIdeal_eq_span [(Ideal.span {π}).IsPrime] (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.AtPrime S (Ideal.span {π})] [IsLocalRing S] :
    maximalIdeal S = Ideal.span {algebraMap R S π} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {π}) S, Ideal.map_span,
    Set.image_singleton]

private lemma algebraMap_atPrime_injective [(Ideal.span {π}).IsPrime] (S : Type*) [CommRing S]
    [Algebra R S] [IsLocalization.AtPrime S (Ideal.span {π})] [IsDomain R] :
    Function.Injective (algebraMap R S) :=
  IsLocalization.injective S (Ideal.span {π}).primeCompl_le_nonZeroDivisors

private lemma isDomain_atPrime [(Ideal.span {π}).IsPrime] (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.AtPrime S (Ideal.span {π})] [IsDomain R] : IsDomain S :=
  IsLocalization.isDomain_of_le_nonZeroDivisors S (Ideal.span {π}).primeCompl_le_nonZeroDivisors

private lemma isDiscreteValuationRing [(Ideal.span {π}).IsPrime] (S : Type*) [CommRing S]
    [Algebra R S] [IsLocalization.AtPrime S (Ideal.span {π})] [IsDomain R] [IsNoetherianRing R]
    [IsDomain S] (hπ : π ≠ 0) : IsDiscreteValuationRing S := by
  have := IsLocalization.AtPrime.isLocalRing S (Ideal.span {π})
  have : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing (Ideal.span {π}).primeCompl S inferInstance
  have hne : algebraMap R S π ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap_atPrime_injective (π := π) S)).2 hπ
  have hf : ¬ IsField S := by
    rw [isField_iff_maximalIdeal_eq, maximalIdeal_eq_span (π := π) S, Ideal.span_singleton_eq_bot]
    exact hne
  refine ((IsDiscreteValuationRing.TFAE S hf).out 1 5).2 ?_
  exact ⟨⟨_, maximalIdeal_eq_span (π := π) S⟩⟩

private lemma irreducible_algebraMap [(Ideal.span {π}).IsPrime] (S : Type*) [CommRing S]
    [Algebra R S] [IsLocalization.AtPrime S (Ideal.span {π})] [IsDomain R] [IsNoetherianRing R]
    (hπ : π ≠ 0) : Irreducible (algebraMap R S π) := by
  have := isDomain_atPrime (π := π) S
  have := isDiscreteValuationRing (π := π) S hπ
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 (maximalIdeal_eq_span S)

private lemma exists_eq_of_pow_mul_of_mul {K : Type*} [CommRing K] [IsDomain K] [Algebra R K]
    [FaithfulSMul R K] (hπ : Prime π) {x : K} {n : ℕ} {a b c : R}
    (ha : algebraMap R K (π ^ n) * x = algebraMap R K a) (hb : ¬ π ∣ b)
    (hc : algebraMap R K b * x = algebraMap R K c) : ∃ r : R, algebraMap R K r = x := by
  have hinj := FaithfulSMul.algebraMap_injective R K
  have := hinj.isDomain
  have h : b * a = π ^ n * c := hinj <| by
    rw [map_mul, map_mul, ← ha, ← hc]; ring
  obtain ⟨r, rfl⟩ : π ^ n ∣ a := hπ.pow_dvd_of_dvd_mul_left n hb ⟨c, h⟩
  refine ⟨r, mul_left_cancel₀ ((map_ne_zero_iff _ hinj).2 (pow_ne_zero n hπ.ne_zero)) ?_⟩
  rw [ha, map_mul]

private lemma range_inf_range [(Ideal.span {π}).IsPrime]
    (A : Type*) [CommRing A] [Algebra R A] [IsLocalization.Away π A]
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S (Ideal.span {π})]
    (K : Type*) [CommRing K] [IsDomain K] [Algebra R K] [FaithfulSMul R K]
    [Algebra A K] [IsScalarTower R A K] [Algebra S K] [IsScalarTower R S K] (hπ : π ≠ 0) :
    (algebraMap A K).range ⊓ (algebraMap S K).range = (algebraMap R K).range := by
  have hp : Prime π := (Ideal.span_singleton_prime hπ).1 inferInstance
  refine le_antisymm ?_ ?_
  · rintro x ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h₁⟩ := IsLocalization.surj (Submonoid.powers π) y
    obtain ⟨⟨c, ⟨b, hb⟩⟩, h₂⟩ := IsLocalization.surj (Ideal.span {π}).primeCompl z
    refine exists_eq_of_pow_mul_of_mul hp (n := n) (a := a) (c := c) ?_
      (mem_primeCompl_span.1 hb) ?_
    · rw [IsScalarTower.algebraMap_apply R A K, IsScalarTower.algebraMap_apply R A K a, ← h₁,
        map_mul, hy, mul_comm]
    · rw [IsScalarTower.algebraMap_apply R S K, IsScalarTower.algebraMap_apply R S K c, ← h₂,
        map_mul, hz, mul_comm]
  · rintro _ ⟨r, rfl⟩
    exact ⟨⟨algebraMap R A r, (IsScalarTower.algebraMap_apply R A K r).symm⟩,
      ⟨algebraMap R S r, (IsScalarTower.algebraMap_apply R S K r).symm⟩⟩

private lemma algebraMap_away_injective (A : Type*) [CommRing A] [Algebra R A]
    [IsLocalization.Away π A] (K : Type*) [CommRing K] [IsDomain K] [Algebra R K]
    [FaithfulSMul R K] [Algebra A K] [IsScalarTower R A K] :
    Function.Injective (algebraMap A K) := by
  set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hinj := FaithfulSMul.algebraMap_injective R K
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers π) y
  have h := congrArg (algebraMap A K) (IsLocalization.mk'_spec A a s)
  rw [map_mul, hy, zero_mul, ← IsScalarTower.algebraMap_apply, eq_comm,
    map_eq_zero_iff _ hinj] at h
  simp [h]

private lemma exists_algebraMap_eq [(Ideal.span {π}).IsPrime]
    {A : Type*} [CommRing A] [Algebra R A] [IsLocalization.Away π A]
    {S : Type*} [CommRing S] [Algebra R S] [IsLocalization.AtPrime S (Ideal.span {π})]
    (K : Type*) [CommRing K] [IsDomain K] [Algebra R K] [FaithfulSMul R K]
    [Algebra A K] [IsScalarTower R A K] [Algebra S K] [IsScalarTower R S K]
    (hπ : π ≠ 0) {y : A} {z : S} (h : algebraMap A K y = algebraMap S K z) :
    ∃ r : R, algebraMap R A r = y := by
  obtain ⟨r, hr⟩ : algebraMap A K y ∈ (algebraMap R K).range := by
    rw [← range_inf_range A S K hπ]
    exact ⟨⟨y, rfl⟩, ⟨z, h.symm⟩⟩
  exact ⟨r, algebraMap_away_injective (π := π) A K (by rw [← IsScalarTower.algebraMap_apply, hr])⟩

private lemma exists_unit_algebraMap_eq [(Ideal.span {π}).IsPrime]
    {A : Type*} [CommRing A] [Algebra R A] [IsLocalization.Away π A]
    {S : Type*} [CommRing S] [Algebra R S] [IsLocalization.AtPrime S (Ideal.span {π})]
    (K : Type*) [CommRing K] [IsDomain K] [Algebra R K] [FaithfulSMul R K]
    [Algebra A K] [IsScalarTower R A K] [Algebra S K] [IsScalarTower R S K]
    (hπ : π ≠ 0) {y : A} (hy : IsUnit y) {z : S} (hz : IsUnit z)
    (h : algebraMap A K y = algebraMap S K z) :
    ∃ r : R, IsUnit r ∧ algebraMap R A r = y := by
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := hz
  have h' : algebraMap A K (y⁻¹ : Aˣ) = algebraMap S K (z⁻¹ : Sˣ) := by
    refine mul_left_cancel₀ (y.isUnit.map (algebraMap A K)).ne_zero ?_
    rw [← map_mul, Units.mul_inv, map_one, h, ← map_mul, Units.mul_inv, map_one]
  obtain ⟨r, hr⟩ := exists_algebraMap_eq K hπ h
  obtain ⟨r', hr'⟩ := exists_algebraMap_eq K hπ h'
  refine ⟨r, IsUnit.of_mul_eq_one r' (FaithfulSMul.algebraMap_injective R K ?_), hr⟩
  rw [IsScalarTower.algebraMap_apply R A K, map_mul, hr, hr', Units.mul_inv, map_one, map_one]

private lemma existsUnique_zpow_mul_eq_unit {S K : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Field K] [Algebra S K] [IsFractionRing S K] {ϖ : S}
    (hϖ : Irreducible ϖ) {x : K} (hx : x ≠ 0) :
    ∃! a : ℤ, ∃ u : S, IsUnit u ∧ algebraMap S K u = algebraMap S K ϖ ^ a * x := by
  have hinj := IsFractionRing.injective S K
  have h0 : algebraMap S K ϖ ≠ 0 := (map_ne_zero_iff _ hinj).2 hϖ.ne_zero
  have key : ∀ (a b : ℤ) (u v : S), IsUnit v → algebraMap S K u = algebraMap S K ϖ ^ a * x →
      algebraMap S K v = algebraMap S K ϖ ^ b * x → b ≤ a := by
    intro a b u v hv h₁ h₂
    by_contra! hlt
    obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + (n + 1 : ℕ) := ⟨(b - a - 1).toNat, by push_cast; omega⟩
    have : v = ϖ * (ϖ ^ n * u) := hinj <| by
      rw [h₂, hn, zpow_add₀ h0, zpow_natCast, map_mul, map_mul, map_pow, h₁]; ring
    exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left (this ▸ hv))
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
  obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hq0 hϖ
  refine existsUnique_of_exists_of_unique ⟨(n : ℤ) - m, (u * v⁻¹ : Sˣ), Units.isUnit _, ?_⟩ ?_
  · have hv : algebraMap S K v ≠ 0 := (v.isUnit.map _).ne_zero
    rw [zpow_sub₀ h0]
    simp only [Units.val_mul, map_mul, map_units_inv, map_pow, zpow_natCast]
    field_simp
  · rintro a b ⟨u, hu, h₁⟩ ⟨v, hv, h₂⟩
    exact le_antisymm (key b a v u hu h₂ h₁) (key a b u v hv h₁ h₂)

end PrimeElement

/-! ## Prime divisor sections on an integral locally Noetherian scheme -/

section PrimeSection

private lemma germ_res {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U) {x : X} (hx : x ∈ V)
    (s : Γ(X, U)) :
    X.presheaf.germ V x hx (X.presheaf.map (homOfLE h).op s) = X.presheaf.germ U x (h hx) s := by
  rw [X.presheaf.germ_res_apply (homOfLE h) x hx s]

private lemma exists_unit_eq_res {X : Scheme.{0}} (t : Γ(X, ⊤)) :
    ∃ τ : Γ(X, X.basicOpen t)ˣ,
      (τ : Γ(X, X.basicOpen t)) = X.presheaf.map (homOfLE le_top).op t :=
  ⟨(X.toRingedSpace.isUnit_res_basicOpen t).unit, rfl⟩

private lemma genericPoint_mem {X : Scheme.{0}} [IsIntegral X] {W : X.Opens} {x : X} (hx : x ∈ W) :
    genericPoint X ∈ W :=
  ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨x, trivial, hx⟩

private lemma genericPoint_mem_basicOpen {X : Scheme.{0}} [IsIntegral X] {W : X.Opens}
    {s : Γ(X, W)} (hs : s ≠ 0) : genericPoint X ∈ X.basicOpen s := by
  have hne : X.basicOpen s ≠ ⊥ := fun h ↦ hs ((basicOpen_eq_bot_iff s).mp h)
  obtain ⟨x, hx⟩ : ∃ x, x ∈ X.basicOpen s := by
    by_contra hcon
    exact hne (eq_bot_iff.mpr fun x hx ↦ (hcon ⟨x, hx⟩).elim)
  exact genericPoint_mem hx

private lemma algebraMap_germ {X : Scheme.{0}} [IsIntegral X] {W : X.Opens} {x : X} (hx : x ∈ W)
    (s : Γ(X, W)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ W x hx s) =
      X.presheaf.germ W (genericPoint X) (genericPoint_mem hx) s := by
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField]

private lemma eq_of_germ_eq {X : Scheme.{0}} [IsIntegral X] {W : X.Opens} {s s' : Γ(X, W)}
    (h : ∀ hW : genericPoint X ∈ W,
      X.presheaf.germ W _ hW s = X.presheaf.germ W _ hW s') : s = s' := by
  by_cases hW : genericPoint X ∈ W
  · exact germ_injective_of_isIntegral X (genericPoint X) hW (h hW)
  · refine TopCat.Presheaf.section_ext X.sheaf W s s' fun x hx ↦ ?_
    exact (hW (genericPoint_mem hx)).elim

private lemma res_inf_injective {X : Scheme.{0}} [IsIntegral X] {D : X.Opens}
    (hD : genericPoint X ∈ D) (W : X.Opens) :
    Function.Injective (X.presheaf.map (homOfLE (inf_le_left : W ⊓ D ≤ W)).op) := by
  intro s s' hss
  refine eq_of_germ_eq fun hW ↦ ?_
  have hWD : genericPoint X ∈ W ⊓ D := ⟨hW, hD⟩
  rw [← germ_res (inf_le_left : W ⊓ D ≤ W) hWD s, ← germ_res (inf_le_left : W ⊓ D ≤ W) hWD s', hss]

private lemma mem_primeIdealOf_iff {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (x : U)
    (s : Γ(X, U)) : s ∈ (hU.primeIdealOf x).asIdeal ↔ x.1 ∉ X.basicOpen s := by
  rw [hU.primeIdealOf_eq_map_closedPoint x, X.mem_basicOpen s x.1 x.2]
  change X.presheaf.germ U x.1 x.2 s ∈ IsLocalRing.maximalIdeal _ ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

private lemma primeIdealOf_eq_span {X : Scheme.{0}} {t : Γ(X, ⊤)} {η : X}
    (hη : ∀ x : X, x ∉ X.basicOpen t ↔ η ⤳ x)
    (hp : ∀ U : X.Opens, IsAffineOpen U → η ∈ U →
      Prime (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t))
    {U : X.Opens} (hU : IsAffineOpen U) (h : η ∈ U) :
    (hU.primeIdealOf ⟨η, h⟩).asIdeal =
      Ideal.span {X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t} := by
  have hπ := hp U hU h
  have hηt : η ∉ X.basicOpen t := (hη η).mpr (specializes_refl η)
  have hP : (Ideal.span {X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t}).IsPrime :=
    isPrime_span hπ
  apply le_antisymm
  · let P : PrimeSpectrum Γ(X, U) := ⟨_, hP⟩
    let y : U := hU.isoSpec.inv P
    have hy : hU.primeIdealOf y = P := by
      change hU.isoSpec.hom (hU.isoSpec.inv P) = P
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    have hyt : y.1 ∉ X.basicOpen t := by
      intro hyt
      have hmem : X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t ∈ (hU.primeIdealOf y).asIdeal := by
        rw [hy]
        exact Ideal.subset_span rfl
      rw [mem_primeIdealOf_iff hU y, Scheme.basicOpen_res] at hmem
      exact hmem ⟨y.2, hyt⟩
    have hsp : (⟨η, h⟩ : U) ⤳ y :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp ((hη y.1).mp hyt)
    have hsp' := hsp.map hU.isoSpec.hom.continuous
    rw [← PrimeSpectrum.le_iff_specializes] at hsp'
    change (hU.primeIdealOf ⟨η, h⟩).asIdeal ≤ (hU.primeIdealOf y).asIdeal at hsp'
    rwa [hy] at hsp'
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_primeIdealOf_iff hU ⟨η, h⟩,
      Scheme.basicOpen_res]
    exact fun hm ↦ hηt hm.2

private lemma isDiscreteValuationRing_stalk {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {t : Γ(X, ⊤)} {η : X} (hη : ∀ x : X, x ∉ X.basicOpen t ↔ η ⤳ x)
    (hp : ∀ U : X.Opens, IsAffineOpen U → η ∈ U →
      Prime (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t)) :
    IsDiscreteValuationRing (X.presheaf.stalk η) ∧
      Irreducible (X.presheaf.germ ⊤ η trivial t) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  have hπ := hp U hU hηU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Nonempty U := ⟨⟨η, hηU⟩⟩
  have := isPrime_span hπ
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨η, hηU⟩ : U)
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk η)
      (Ideal.span {X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t}) := by
    have h0 := hU.isLocalization_stalk ⟨η, hηU⟩
    unfold IsLocalization.AtPrime at h0 ⊢
    convert h0 using 3
    exact (primeIdealOf_eq_span hη hp hU hηU).symm
  refine ⟨isDiscreteValuationRing (X.presheaf.stalk η) hπ.ne_zero, ?_⟩
  have hirr := irreducible_algebraMap (X.presheaf.stalk η) hπ.ne_zero
  convert hirr using 1
  exact (germ_res le_top hηU t).symm

private lemma t_ne_zero {X : Scheme.{0}} {t : Γ(X, ⊤)} {η : X}
    (hp : ∀ U : X.Opens, IsAffineOpen U → η ∈ U →
      Prime (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t)) : t ≠ 0 := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  intro ht
  have := (hp V hV hηV).ne_zero
  rw [ht, map_zero] at this
  exact this rfl

private lemma exists_section_restrict_eq_of_germ_eq {X : Scheme.{0}} [IsIntegral X] {t : Γ(X, ⊤)}
    {η : X} {V : X.Opens} (hV : IsAffineOpen V) (hηV : η ∈ V)
    (hπ : Prime (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t))
    (hq : (hV.primeIdealOf ⟨η, hηV⟩).asIdeal =
      Ideal.span {X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t})
    (hY : genericPoint X ∈ X.basicOpen (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t))
    (y : Γ(X, X.basicOpen (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t)))
    (z : X.presheaf.stalk η)
    (h : X.presheaf.germ _ (genericPoint X) hY y =
      algebraMap (X.presheaf.stalk η) X.functionField z) :
    ∃ r : Γ(X, V), X.presheaf.map (homOfLE (X.basicOpen_le _)).op r = y ∧
      (IsUnit y → IsUnit z → IsUnit r) := by
  have := isPrime_span hπ
  have : Nonempty V := ⟨⟨η, hηV⟩⟩
  have : Nonempty (X.basicOpen (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t)) := ⟨⟨_, hY⟩⟩
  let _ : Algebra Γ(X, V) Γ(X, X.basicOpen (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t)) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le _)).op).hom.toAlgebra
  have : IsLocalization.Away (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t)
      Γ(X, X.basicOpen (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t)) :=
    hV.isLocalization_basicOpen _
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨η, hηV⟩ : V)
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk η)
      (Ideal.span {X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t}) := by
    have h0 := hV.isLocalization_stalk ⟨η, hηV⟩
    unfold IsLocalization.AtPrime at h0 ⊢
    convert h0 using 3
    exact hq.symm
  have : IsScalarTower Γ(X, V)
      Γ(X, X.basicOpen (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t)) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (germ_res (X.basicOpen_le _) hY a).symm
  have : FaithfulSMul Γ(X, V) X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (X.germToFunctionField_injective V)
  have : IsScalarTower Γ(X, V) (X.presheaf.stalk η) X.functionField :=
    functionField_isScalarTower X V ⟨η, hηV⟩
  have hh : algebraMap _ X.functionField y = algebraMap (X.presheaf.stalk η) X.functionField z := h
  obtain ⟨r, hr⟩ := exists_algebraMap_eq X.functionField hπ.ne_zero hh
  refine ⟨r, hr, fun hy hz ↦ ?_⟩
  obtain ⟨r', hr'u, hr'⟩ := exists_unit_algebraMap_eq X.functionField hπ.ne_zero hy hz hh
  have hinj := IsLocalization.injective
    (M := Submonoid.powers (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t))
    Γ(X, X.basicOpen (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t))
    (powers_le_nonZeroDivisors_of_noZeroDivisors hπ.ne_zero)
  exact (hinj (hr'.trans hr.symm)) ▸ hr'u

private lemma exists_res_eq {X : Scheme.{0}} [IsIntegral X] {t : Γ(X, ⊤)} {η : X}
    (hη : ∀ x : X, x ∉ X.basicOpen t ↔ η ⤳ x)
    (hp : ∀ U : X.Opens, IsAffineOpen U → η ∈ U →
      Prime (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t))
    {W : X.Opens} (r : Γ(X, W ⊓ X.basicOpen t))
    (hr : ∀ h : η ∈ W, ∃ z : X.presheaf.stalk η, algebraMap _ X.functionField z =
      X.presheaf.germ (W ⊓ X.basicOpen t) (genericPoint X)
        ⟨genericPoint_mem h, genericPoint_mem_basicOpen (t_ne_zero hp)⟩ r) :
    ∃ s : Γ(X, W), X.presheaf.map (homOfLE inf_le_left).op s = r := by
  classical
  have hloc : ∀ x : {x // x ∈ W ∧ x ∉ X.basicOpen t},
      ∃ V : X.Opens, IsAffineOpen V ∧ x.1 ∈ V ∧ V ≤ W := fun x ↦ by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open x.2.1 W.isOpen
    exact ⟨V, hV, hxV, hVW⟩
  choose V hV hxV hVW using hloc
  have hηV : ∀ x, η ∈ V x := fun x ↦ ((hη x.1).mp x.2.2).mem_open (V x).isOpen (hxV x)
  have hgD : genericPoint X ∈ X.basicOpen t := genericPoint_mem_basicOpen (t_ne_zero hp)
  have hsec : ∀ x, ∃ sx : Γ(X, V x),
      X.presheaf.germ (V x) (genericPoint X) (genericPoint_mem (hxV x)) sx =
        X.presheaf.germ (W ⊓ X.basicOpen t) (genericPoint X)
          ⟨genericPoint_mem (hVW x (hηV x)), hgD⟩ r := fun x ↦ by
    have hπ := hp (V x) (hV x) (hηV x)
    have hq := primeIdealOf_eq_span hη hp (hV x) (hηV x)
    have hYle : X.basicOpen (X.presheaf.map (homOfLE (le_top : V x ≤ ⊤)).op t) ≤
        W ⊓ X.basicOpen t := by
      rw [Scheme.basicOpen_res]
      exact fun y hy ↦ ⟨hVW x hy.1, hy.2⟩
    have hY : genericPoint X ∈ X.basicOpen (X.presheaf.map (homOfLE (le_top : V x ≤ ⊤)).op t) := by
      rw [Scheme.basicOpen_res]
      exact ⟨genericPoint_mem (hηV x), hgD⟩
    obtain ⟨z, hz⟩ := hr (hVW x (hηV x))
    obtain ⟨sx, hsx, -⟩ := exists_section_restrict_eq_of_germ_eq (hV x) (hηV x) hπ hq hY
      (X.presheaf.map (homOfLE hYle).op r) z (by rw [germ_res]; exact hz.symm)
    refine ⟨sx, ?_⟩
    rw [← germ_res (X.basicOpen_le _) hY sx, hsx, germ_res]
  choose sx hsx using hsec
  let O : Option {x // x ∈ W ∧ x ∉ X.basicOpen t} → X.Opens :=
    fun i ↦ i.elim (W ⊓ X.basicOpen t) V
  let f : ∀ i, Γ(X, O i) := fun i ↦ Option.rec (motive := fun i ↦ Γ(X, O i)) r sx i
  have hOW : ∀ i, O i ≤ W := fun i ↦ by cases i with | none => exact inf_le_left | some x => exact hVW x
  have hcov : W ≤ iSup O := fun y hy ↦ by
    by_cases hyt : y ∈ X.basicOpen t
    · exact (le_iSup O none) ⟨hy, hyt⟩
    · exact (le_iSup O (some ⟨y, hy, hyt⟩)) (hxV ⟨y, hy, hyt⟩)
  have hgerm : ∀ i (hi : genericPoint X ∈ O i),
      X.presheaf.germ (O i) (genericPoint X) hi (f i) =
        X.presheaf.germ (W ⊓ X.basicOpen t) (genericPoint X) ⟨hOW i hi, hgD⟩ r := fun i hi ↦ by
    cases i with | none => rfl | some x => exact hsx x
  have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.1 O f := fun i j ↦ eq_of_germ_eq fun hij ↦ by
    change X.presheaf.germ _ _ hij (X.presheaf.map (Opens.infLELeft (O i) (O j)).op (f i)) =
      X.presheaf.germ _ _ hij (X.presheaf.map (Opens.infLERight (O i) (O j)).op (f j))
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hgerm i, hgerm j]
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' O W (fun i ↦ homOfLE (hOW i)) hcov f hcompat
  exact ⟨s, hs none⟩

private lemma isUnit_of_isUnit_res {X : Scheme.{0}} [IsIntegral X] {t : Γ(X, ⊤)} {η : X}
    (hη : ∀ x : X, x ∉ X.basicOpen t ↔ η ⤳ x)
    (hp : ∀ U : X.Opens, IsAffineOpen U → η ∈ U →
      Prime (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t))
    {W : X.Opens} {s : Γ(X, W)}
    (hs : IsUnit (X.presheaf.map (homOfLE (inf_le_left : W ⊓ X.basicOpen t ≤ W)).op s))
    (hsη : η ∈ W → η ∈ X.basicOpen s) : IsUnit s := by
  refine X.toRingedSpace.isUnit_of_isUnit_germ W s fun x hx ↦ ?_
  change IsUnit (X.presheaf.germ W x hx s)
  by_cases hxt : x ∈ X.basicOpen t
  · rw [← germ_res (inf_le_left : W ⊓ X.basicOpen t ≤ W) ⟨hx, hxt⟩ s]
    exact hs.map _
  · obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW0⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
    have hVW : V ≤ W := hVW0
    have hηV : η ∈ V := ((hη x).mp hxt).mem_open V.isOpen hxV
    have hηW : η ∈ W := hVW hηV
    rw [← germ_res hVW hxV s]
    refine IsUnit.map _ ?_
    have hπ := hp V hV hηV
    have hq := primeIdealOf_eq_span hη hp hV hηV
    have hYle : X.basicOpen (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t) ≤
        W ⊓ X.basicOpen t := by
      rw [Scheme.basicOpen_res]
      exact fun y hy ↦ ⟨hVW hy.1, hy.2⟩
    have hY : genericPoint X ∈ X.basicOpen (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t) := by
      rw [Scheme.basicOpen_res]
      exact ⟨genericPoint_mem hηV, genericPoint_mem_basicOpen (t_ne_zero hp)⟩
    have hres : X.presheaf.map (homOfLE hYle).op (X.presheaf.map (homOfLE inf_le_left).op s) =
        X.presheaf.map (homOfLE (X.basicOpen_le _)).op (X.presheaf.map (homOfLE hVW).op s) := by
      change rs X hYle (rs X inf_le_left s) = rs X _ (rs X hVW s)
      rw [rs_rs, rs_rs]
    have hz : IsUnit (X.presheaf.germ V η hηV (X.presheaf.map (homOfLE hVW).op s)) := by
      rw [germ_res]
      exact (X.mem_basicOpen s η hηW).mp (hsη hηW)
    obtain ⟨r, hr, hru⟩ := exists_section_restrict_eq_of_germ_eq hV hηV hπ hq hY
      (X.presheaf.map (homOfLE (X.basicOpen_le _)).op (X.presheaf.map (homOfLE hVW).op s))
      (X.presheaf.germ V η hηV (X.presheaf.map (homOfLE hVW).op s))
      (by rw [algebraMap_germ, germ_res, germ_res])
    have hinj : r = X.presheaf.map (homOfLE hVW).op s := eq_of_germ_eq fun _ ↦ by
      rw [← germ_res (X.basicOpen_le _) hY r, hr, germ_res]
    rw [← hinj]
    exact hru (hres ▸ hs.map _) hz

private lemma germ_eq_mul_germ {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
    {g : ∀ a b, Γ(X, U a ⊓ U b)} {D : X.Opens} {r : ∀ a, Γ(X, U a ⊓ D)}
    (hr : ∀ a b, X.presheaf.map (homOfLE (inf_le_inf_right D inf_le_left)).op (r a) =
      X.presheaf.map (homOfLE (inf_le_left : U a ⊓ U b ⊓ D ≤ U a ⊓ U b)).op (g a b) *
        X.presheaf.map (homOfLE (inf_le_inf_right D inf_le_right)).op (r b))
    {a b : ι} {x : X} (ha : x ∈ U a ⊓ D) (hb : x ∈ U b ⊓ D) :
    X.presheaf.germ _ x ha (r a) =
      X.presheaf.germ _ x (show x ∈ U a ⊓ U b from ⟨ha.1, hb.1⟩) (g a b) *
        X.presheaf.germ _ x hb (r b) := by
  have hx : x ∈ U a ⊓ U b ⊓ D := ⟨⟨ha.1, hb.1⟩, ha.2⟩
  have h := congrArg (X.presheaf.germ _ x hx) (hr a b)
  rwa [map_mul, germ_res, germ_res, germ_res] at h

private lemma compatible_of_res_eq {X : Scheme.{0}} [IsIntegral X] {ι : Type} {U : ι → X.Opens}
    {g : ∀ a b, Γ(X, U a ⊓ U b)} {D : X.Opens} (hD : genericPoint X ∈ D) {r : ∀ a, Γ(X, U a ⊓ D)}
    (hr : ∀ a b, X.presheaf.map (homOfLE (inf_le_inf_right D inf_le_left)).op (r a) =
      X.presheaf.map (homOfLE (inf_le_left : U a ⊓ U b ⊓ D ≤ U a ⊓ U b)).op (g a b) *
        X.presheaf.map (homOfLE (inf_le_inf_right D inf_le_right)).op (r b))
    (c : Γ(X, D)) {s : ∀ a, Γ(X, U a)}
    (hs : ∀ a, X.presheaf.map (homOfLE inf_le_left).op (s a) =
      X.presheaf.map (homOfLE inf_le_right).op c * r a) (a b : ι) :
    X.presheaf.map (homOfLE inf_le_left).op (s a) =
      g a b * X.presheaf.map (homOfLE inf_le_right).op (s b) := by
  refine eq_of_germ_eq fun hab ↦ ?_
  have hga : genericPoint X ∈ U a ⊓ D := ⟨hab.1, hD⟩
  have hgb : genericPoint X ∈ U b ⊓ D := ⟨hab.2, hD⟩
  rw [map_mul, germ_res, germ_res,
    ← germ_res (inf_le_left : U a ⊓ D ≤ U a) hga (s a), hs a,
    ← germ_res (inf_le_left : U b ⊓ D ≤ U b) hgb (s b), hs b,
    map_mul, map_mul, germ_res, germ_res, germ_eq_mul_germ hr hga hgb]
  ring

private lemma mem_basicOpen_of_compatible {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
    {g : ∀ a b, Γ(X, U a ⊓ U b)} (hg : ∀ a b, IsUnit (g a b)) {s : ∀ a, Γ(X, U a)}
    (hs : ∀ a b, X.presheaf.map (homOfLE inf_le_left).op (s a) =
      g a b * X.presheaf.map (homOfLE inf_le_right).op (s b))
    {a b : ι} {x : X} (ha : x ∈ U a) (hb : x ∈ X.basicOpen (s b)) : x ∈ X.basicOpen (s a) := by
  have hxb : x ∈ U b := X.basicOpen_le (s b) hb
  have hab : x ∈ U a ⊓ U b := ⟨ha, hxb⟩
  have h := congrArg (X.presheaf.germ _ x hab) (hs a b)
  rw [map_mul, germ_res, germ_res] at h
  rw [X.mem_basicOpen (s a) x ha, h]
  exact ((hg a b).map (X.presheaf.germ _ x hab).hom).mul ((X.mem_basicOpen (s b) x hxb).mp hb)

private lemma exists_zpow_mul_normalized {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {t : Γ(X, ⊤)} {η : X} (hη : ∀ x : X, x ∉ X.basicOpen t ↔ η ⤳ x)
    (hp : ∀ U : X.Opens, IsAffineOpen U → η ∈ U →
      Prime (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t))
    {ι : Type} {U : ι → X.Opens} {g : ∀ a b, Γ(X, U a ⊓ U b)}
    {a₀ : ι} (ha₀ : η ∈ U a₀) (τ : Γ(X, X.basicOpen t)ˣ)
    (hτ : (τ : Γ(X, X.basicOpen t)) = X.presheaf.map (homOfLE le_top).op t)
    {r : ∀ a, Γ(X, U a ⊓ X.basicOpen t)}
    (hr : ∀ a b, X.presheaf.map (homOfLE (inf_le_inf_right _ inf_le_left)).op (r a) =
      X.presheaf.map (homOfLE (inf_le_left : U a ⊓ U b ⊓ X.basicOpen t ≤ U a ⊓ U b)).op (g a b) *
        X.presheaf.map (homOfLE (inf_le_inf_right _ inf_le_right)).op (r b))
    (hf : ∀ h : genericPoint X ∈ U a₀ ⊓ X.basicOpen t, X.presheaf.germ _ _ h (r a₀) ≠ 0) :
    ∃ n : ℤ, ∃ s : ∀ a, Γ(X, U a), η ∈ X.basicOpen (s a₀) ∧
      (∀ a b, X.presheaf.map (homOfLE inf_le_left).op (s a) =
        g a b * X.presheaf.map (homOfLE inf_le_right).op (s b)) ∧
      ∀ a, X.presheaf.map (homOfLE inf_le_left).op (s a) =
        X.presheaf.map (homOfLE inf_le_right).op (↑(τ ^ n) : Γ(X, X.basicOpen t)) * r a := by
  have hgD : genericPoint X ∈ X.basicOpen t := genericPoint_mem_basicOpen (t_ne_zero hp)
  have hga₀ : genericPoint X ∈ U a₀ := genericPoint_mem ha₀
  have ⟨hdvr, hirr⟩ := isDiscreteValuationRing_stalk hη hp
  have := hdvr
  have hφ : ∀ n : ℤ, X.presheaf.germ _ (genericPoint X) hgD (↑(τ ^ n) : Γ(X, X.basicOpen t)) =
      (algebraMap (X.presheaf.stalk η) X.functionField (X.presheaf.germ ⊤ η trivial t)) ^ n := by
    intro n
    have h1 : X.presheaf.germ _ (genericPoint X) hgD (τ : Γ(X, X.basicOpen t)) =
        algebraMap _ X.functionField (X.presheaf.germ ⊤ η trivial t) := by
      rw [hτ, germ_res, algebraMap_germ]
    rw [← h1]
    change (Units.map (X.presheaf.germ _ (genericPoint X) hgD).hom.toMonoidHom (τ ^ n) :
      X.functionField) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  obtain ⟨n, ⟨u, hu, hun⟩, -⟩ :=
    existsUnique_zpow_mul_eq_unit (K := X.functionField) hirr (hf ⟨hga₀,hgD⟩)
  have hext : ∀ a, ∃ sa : Γ(X, U a), X.presheaf.map (homOfLE inf_le_left).op sa =
      X.presheaf.map (homOfLE inf_le_right).op (↑(τ ^ n) : Γ(X, X.basicOpen t)) * r a := fun a ↦ by
    refine exists_res_eq hη hp _ fun hηa ↦ ?_
    refine ⟨X.presheaf.germ _ η (⟨hηa, ha₀⟩ : η ∈ U a ⊓ U a₀) (g a a₀) * u, ?_⟩
    rw [map_mul, map_mul, hun, algebraMap_germ, germ_res, hφ n,
      germ_eq_mul_germ hr ⟨genericPoint_mem hηa, hgD⟩ ⟨hga₀, hgD⟩]
    ring
  choose s hs using hext
  have hcomp := compatible_of_res_eq hgD hr (↑(τ ^ n) : Γ(X, X.basicOpen t)) hs
  have hηs₀ : η ∈ X.basicOpen (s a₀) := by
    rw [X.mem_basicOpen (s a₀) η ha₀]
    have hsu : X.presheaf.germ (U a₀) η ha₀ (s a₀) = u := by
      apply IsFractionRing.injective (X.presheaf.stalk η) X.functionField
      rw [hun, algebraMap_germ, ← germ_res (inf_le_left : U a₀ ⊓ X.basicOpen t ≤ U a₀)
        ⟨hga₀, hgD⟩ (s a₀), hs a₀, map_mul, germ_res, hφ n]
    exact hsu ▸ hu
  exact ⟨n, s, hηs₀, hcomp, hs⟩

private lemma exists_zpow_mul_isUnit {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {t : Γ(X, ⊤)} {η : X} (hη : ∀ x : X, x ∉ X.basicOpen t ↔ η ⤳ x)
    (hp : ∀ U : X.Opens, IsAffineOpen U → η ∈ U →
      Prime (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t))
    {ι : Type} {U : ι → X.Opens} {g : ∀ a b, Γ(X, U a ⊓ U b)}
    (hU : ∀ x : X, ∃ a, x ∈ U a) (hg : ∀ a b, IsUnit (g a b)) (τ : Γ(X, X.basicOpen t)ˣ)
    (hτ : (τ : Γ(X, X.basicOpen t)) = X.presheaf.map (homOfLE le_top).op t)
    {r : ∀ a, Γ(X, U a ⊓ X.basicOpen t)}
    (hr : ∀ a b, X.presheaf.map (homOfLE (inf_le_inf_right _ inf_le_left)).op (r a) =
      X.presheaf.map (homOfLE (inf_le_left : U a ⊓ U b ⊓ X.basicOpen t ≤ U a ⊓ U b)).op (g a b) *
        X.presheaf.map (homOfLE (inf_le_inf_right _ inf_le_right)).op (r b))
    (hru : ∀ a, IsUnit (r a)) :
    ∃ n : ℤ, ∃ s : ∀ a, Γ(X, U a), (∀ a, IsUnit (s a)) ∧
      (∀ a b, X.presheaf.map (homOfLE inf_le_left).op (s a) =
        g a b * X.presheaf.map (homOfLE inf_le_right).op (s b)) ∧
      ∀ a, X.presheaf.map (homOfLE inf_le_left).op (s a) =
        X.presheaf.map (homOfLE inf_le_right).op (↑(τ ^ n) : Γ(X, X.basicOpen t)) * r a := by
  obtain ⟨a₀, ha₀⟩ := hU η
  have hn (h : genericPoint X ∈ U a₀ ⊓ X.basicOpen t) :
      X.presheaf.germ _ _ h (r a₀) ≠ 0 := ((hru a₀).map _).ne_zero
  obtain ⟨n, s, hηs₀, hcomp, hs⟩ := exists_zpow_mul_normalized hη hp ha₀ τ hτ hr hn
  refine ⟨n, s, fun a ↦ isUnit_of_isUnit_res hη hp ?_ fun hηa ↦
    mem_basicOpen_of_compatible hg hcomp hηa hηs₀, hcomp, hs⟩
  rw [hs a]
  exact ((τ ^ n).isUnit.map _).mul (hru a)

private lemma zpow_eq_zero {A B : Type*} [CommRing A] [CommRing B] (ρ : A →+* B)
    (hρ : Function.Injective ρ) {σ u p : A} (hσ : IsUnit σ) (hu : IsUnit u) (hp : ¬ IsUnit p)
    (τ : Bˣ) (hτ : (τ : B) = ρ p) {n : ℤ} (h : ρ σ = (τ ^ n : Bˣ) * ρ u) : n = 0 := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => rfl
    | succ k =>
      exfalso
      have h' : ρ σ = ρ (p ^ (k + 1) * u) := by
        rw [h, map_mul, map_pow, ← hτ, zpow_natCast, Units.val_pow_eq_pow_val]
      have hσ' : IsUnit (p ^ (k + 1) * u) := hρ h' ▸ hσ
      exact hp ((isUnit_pow_iff (Nat.succ_ne_zero k)).mp (isUnit_of_mul_isUnit_left hσ'))
  · cases k with
    | zero => simp
    | succ k =>
      exfalso
      have e : ((τ ^ (-((k + 1 : ℕ) : ℤ)) : Bˣ) : B) * ((τ ^ (k + 1) : Bˣ) : B) = 1 := by
        rw [← Units.val_mul, zpow_neg, zpow_natCast, inv_mul_cancel, Units.val_one]
      have h' : ρ (σ * p ^ (k + 1)) = ρ u := by
        rw [map_mul, map_pow, h, ← hτ, ← Units.val_pow_eq_pow_val, mul_right_comm, e, one_mul]
      have hu' : IsUnit (σ * p ^ (k + 1)) := (hρ h').symm ▸ hu
      exact hp ((isUnit_pow_iff (Nat.succ_ne_zero k)).mp (isUnit_of_mul_isUnit_right hu'))

private lemma res_appLE {X Y : Scheme.{0}} (j : Y ⟶ X) {U : X.Opens} {W W' : Y.Opens}
    (h : W ≤ j ⁻¹ᵁ U) (h' : W' ≤ W) (s : Γ(X, U)) :
    Y.presheaf.map (homOfLE h').op (j.appLE U W h s) = j.appLE U W' (h'.trans h) s := by
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]

private lemma appLE_res {X Y : Scheme.{0}} (j : Y ⟶ X) {U U' : X.Opens} {W : Y.Opens}
    (h : W ≤ j ⁻¹ᵁ U') (h' : U' ≤ U) (s : Γ(X, U)) :
    j.appLE U' W h (X.presheaf.map (homOfLE h').op s) =
      j.appLE U W (h.trans (j.preimage_mono h')) s := by
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]

private lemma appLE_appLE {X Y Z : Scheme.{0}} (i : Z ⟶ Y) (j : Y ⟶ X) {k : Z ⟶ X} (hk : i ≫ j = k)
    {U : X.Opens} {W : Y.Opens} {A : Z.Opens} (h : W ≤ j ⁻¹ᵁ U) (h' : A ≤ i ⁻¹ᵁ W)
    (h'' : A ≤ k ⁻¹ᵁ U) (s : Γ(X, U)) :
    i.appLE W A h' (j.appLE U W h s) = k.appLE U A h'' s := by
  subst hk
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]

private lemma appLE_bijective {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j] {U : X.Opens}
    (hU : U ≤ j.opensRange) {W : Y.Opens} (h : W = j ⁻¹ᵁ U) :
    Function.Bijective (j.appLE U W h.le) := by
  subst h
  rw [Scheme.Hom.appLE_eq_app]
  have := j.isIso_app U hU
  exact ConcreteCategory.bijective_of_isIso _

private lemma eq_preimage_inf {X Y : Scheme.{0}} {j : Y ⟶ X} [IsOpenImmersion j] {D U : X.Opens}
    (hj : j.opensRange = D) {W : Y.Opens} (h : W = j ⁻¹ᵁ U) : W = j ⁻¹ᵁ (U ⊓ D) := by
  subst h hj
  exact le_antisymm (fun y hy ↦ ⟨hy, y, rfl⟩) fun y hy ↦ hy.1

private lemma appLE_injective {X Y : Scheme.{0}} [IsIntegral X] (j : Y ⟶ X) [IsOpenImmersion j]
    [Nonempty Y] {U : X.Opens} {W : Y.Opens} (h : W = j ⁻¹ᵁ U) :
    Function.Injective (j.appLE U W h.le) := by
  intro s s' H
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine res_inf_injective (D := j.opensRange) (genericPoint_mem ⟨y, rfl⟩) U
    ((appLE_bijective j inf_le_right (eq_preimage_inf rfl h)).1 ?_)
  rw [appLE_res, appLE_res]
  exact H

private lemma exists_transport {X Y : Scheme.{0}} {t : Γ(X, ⊤)} {j : Y ⟶ X} [IsOpenImmersion j]
    (hj : j.opensRange = X.basicOpen t) {ι : Type} {U : ι → X.Opens} {g : ∀ a b, Γ(X, U a ⊓ U b)}
    {W : ι → Y.Opens} (hW : ∀ a, W a = j ⁻¹ᵁ U a) (r : ∀ a, Γ(Y, W a))
    (hr : ∀ a b, Y.presheaf.map (homOfLE inf_le_left).op (r a) =
      j.appLE (U a ⊓ U b) (W a ⊓ W b) (inf_le_inf (hW a).le (hW b).le) (g a b) *
        Y.presheaf.map (homOfLE inf_le_right).op (r b))
    (τ : Γ(Y, ⊤)ˣ) (hτ : (τ : Γ(Y, ⊤)) = j.appTop t) :
    ∃ (r' : ∀ a, Γ(X, U a ⊓ X.basicOpen t)) (τ' : Γ(X, X.basicOpen t)ˣ),
      (τ' : Γ(X, X.basicOpen t)) = X.presheaf.map (homOfLE le_top).op t ∧
      (∀ a b, X.presheaf.map (homOfLE (inf_le_inf_right _ inf_le_left)).op (r' a) =
        X.presheaf.map (homOfLE (inf_le_left : U a ⊓ U b ⊓ X.basicOpen t ≤ U a ⊓ U b)).op
          (g a b) * X.presheaf.map (homOfLE (inf_le_inf_right _ inf_le_right)).op (r' b)) ∧
      (∀ a, IsUnit (r a) → IsUnit (r' a)) ∧
      ∀ (n : ℤ) (a : ι) (s : Γ(X, U a)), X.presheaf.map (homOfLE inf_le_left).op s =
        X.presheaf.map (homOfLE inf_le_right).op (↑(τ' ^ n) : Γ(X, X.basicOpen t)) * r' a ↔
        j.appLE (U a) (W a) (hW a).le s =
          Y.presheaf.map (homOfLE le_top).op (↑(τ ^ n) : Γ(Y, ⊤)) * r a := by
  have hb := fun a ↦ appLE_bijective j (inf_le_right.trans hj.ge) (eq_preimage_inf hj (hW a))
  choose r' hr' using fun a ↦ (hb a).2 (r a)
  obtain ⟨τ', hτ'⟩ := exists_unit_eq_res t
  have htop : (⊤ : Y.Opens) ≤ j ⁻¹ᵁ X.basicOpen t := fun y _ ↦ hj.le ⟨y, rfl⟩
  have hττ : Units.map (j.appLE _ ⊤ htop).hom.toMonoidHom τ' = τ := by
    ext
    rw [Units.coe_map, hτ, hτ']
    exact (appLE_res j _ _ _).trans (congrArg (fun φ : Γ(X, ⊤) ⟶ Γ(Y, ⊤) ↦ φ t) j.appLE_eq_app)
  refine ⟨r', τ', hτ', fun a b ↦ ?_, fun a h ↦ ?_, fun n a s ↦ ?_⟩
  · have hab : W a ⊓ W b = j ⁻¹ᵁ (U a ⊓ U b) := by rw [hW, hW]; rfl
    refine (appLE_bijective j (inf_le_right.trans hj.ge) (eq_preimage_inf hj hab)).1 ?_
    have := hr a b
    rw [← hr' a, ← hr' b, res_appLE, res_appLE] at this
    rw [map_mul, appLE_res, appLE_res, appLE_res]
    exact this
  · rw [← hr' a] at h
    exact (isUnit_map_iff (RingEquiv.ofBijective _ (hb a)) _).1 h
  · rw [← (hb a).1.eq_iff, map_mul, appLE_res, appLE_res, hr', ← hττ, ← map_zpow, Units.coe_map]
    exact iff_of_eq (congrArg (_ = · * _) (res_appLE j htop le_top _).symm)

private lemma exists_isUnit_appLE_eq {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {t : Γ(X, ⊤)} {η : X} (hη : ∀ x : X, x ∉ X.basicOpen t ↔ η ⤳ x)
    (hp : ∀ U : X.Opens, IsAffineOpen U → η ∈ U →
      Prime (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t))
    {Y : Scheme.{0}} {j : Y ⟶ X} [IsOpenImmersion j] (hj : j.opensRange = X.basicOpen t)
    {ι : Type} {U : ι → X.Opens} {g : ∀ a b, Γ(X, U a ⊓ U b)} {W : ι → Y.Opens}
    (hW : ∀ a, W a = j ⁻¹ᵁ U a) (hU : ∀ x : X, ∃ a, x ∈ U a) (hg : ∀ a b, IsUnit (g a b))
    {r : ∀ a, Γ(Y, W a)}
    (hr : ∀ a b, Y.presheaf.map (homOfLE inf_le_left).op (r a) =
      j.appLE (U a ⊓ U b) (W a ⊓ W b) (inf_le_inf (hW a).le (hW b).le) (g a b) *
        Y.presheaf.map (homOfLE inf_le_right).op (r b))
    (hru : ∀ a, IsUnit (r a)) {T T' : Scheme.{0}} [IsIntegral T] [Nonempty T'] (e : T ⟶ X)
    (k : T' ⟶ T) [IsOpenImmersion k] (e' : T' ⟶ Y) (he : e' ≫ j = k ≫ e)
    {y : T} (hy : e y ∉ X.basicOpen t) {a₀ : ι} {A : T.Opens} (hyA : y ∈ A)
    (hA : A ≤ e ⁻¹ᵁ U a₀) {A' : T'.Opens} (hA' : A' = k ⁻¹ᵁ A) (hA'' : A' ≤ e' ⁻¹ᵁ W a₀)
    {u : Γ(T, A)} (hu : IsUnit u) (hur : k.appLE A A' hA'.le u = e'.appLE (W a₀) A' hA'' (r a₀)) :
    ∃ s : ∀ a, Γ(X, U a), (∀ a, IsUnit (s a)) ∧
      (∀ a b, X.presheaf.map (homOfLE inf_le_left).op (s a) =
        g a b * X.presheaf.map (homOfLE inf_le_right).op (s b)) ∧
      ∀ a, j.appLE (U a) (W a) (hW a).le (s a) = r a := by
  obtain ⟨τ, hτ⟩ : IsUnit (j.appTop t) := by
    obtain ⟨τ', hτ'⟩ := exists_unit_eq_res t
    have htop : (⊤ : Y.Opens) ≤ j ⁻¹ᵁ X.basicOpen t := fun y _ ↦ hj.le ⟨y, rfl⟩
    have := τ'.isUnit.map (j.appLE _ ⊤ htop).hom
    rw [hτ', appLE_res] at this
    rwa [← show j.appLE ⊤ ⊤ _ = j.appTop from j.appLE_eq_app]
  obtain ⟨r', τ', hτ', hr', hu', H⟩ := exists_transport hj hW r hr τ hτ
  obtain ⟨n, s, hsu, hc, hs⟩ :=
    exists_zpow_mul_isUnit hη hp hU hg τ' hτ' hr' fun a ↦ hu' a (hru a)
  simp only [H] at hs
  have hnat : ∀ z : Γ(X, U a₀), k.appLE A A' hA'.le (e.appLE _ A hA z) =
      e'.appLE (W a₀) A' hA'' (j.appLE _ _ (hW a₀).le z) := fun z ↦ by
    have h : A' ≤ (k ≫ e) ⁻¹ᵁ U a₀ := hA'.le.trans (k.preimage_mono hA)
    rw [appLE_appLE k e rfl _ _ h, appLE_appLE e' j he _ _ h]
  let φ : Γ(Y, ⊤) →+* Γ(T', A') :=
    (e'.appLE (W a₀) A' hA'').hom.comp (Y.presheaf.map (homOfLE le_top).op).hom
  obtain rfl : n = 0 := by
    refine zpow_eq_zero (k.appLE A A' hA'.le).hom (appLE_injective k hA')
      ((hsu a₀).map (e.appLE _ A hA).hom) hu
      (p := e.appLE _ A hA (X.presheaf.map (homOfLE (le_top : U a₀ ≤ ⊤)).op t)) (fun H ↦ hy ?_)
      (Units.map φ.toMonoidHom τ) ?_ ?_
    · have := T.basicOpen_of_isUnit H
      rw [Scheme.basicOpen_appLE, Scheme.basicOpen_res] at this
      exact (show y ∈ A ⊓ e ⁻¹ᵁ (U a₀ ⊓ X.basicOpen t) from this.ge hyA).2.2
    · rw [hnat, appLE_res, Units.coe_map, hτ,
        ← show j.appLE ⊤ ⊤ le_top = j.appTop from j.appLE_eq_app]
      exact congrArg (e'.appLE (W a₀) A' hA'') (res_appLE j _ _ _)
    · rw [hnat, hs, map_mul, hur, ← map_zpow, Units.coe_map]
      rfl
  exact ⟨s, hsu, hc, fun a ↦ by simpa using hs a⟩

private lemma isIntegral_of_basicOpen {X Y : Scheme.{0}} {t : Γ(X, ⊤)}
    (ht : ∀ U : X.Opens, IsAffineOpen U →
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t ∈ nonZeroDivisors Γ(X, U))
    (j : Y ⟶ X) [IsOpenImmersion j] [IsIntegral Y] (hj : j.opensRange = X.basicOpen t) :
    IsIntegral X := by
  have hinj : ∀ U : X.Opens, IsAffineOpen U →
      Function.Injective (j.appLE U (j ⁻¹ᵁ U) le_rfl) := fun U hU s s' h ↦ by
    have := hU.isLocalization_basicOpen (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t)
    refine IsLocalization.injective
      Γ(X, X.basicOpen (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t))
      (Submonoid.powers_le.2 (ht U hU)) ?_
    have he : X.basicOpen (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t) =
        U ⊓ X.basicOpen t := X.basicOpen_res _ _
    refine (appLE_bijective j (W := j ⁻¹ᵁ U) (he.le.trans (inf_le_right.trans hj.ge))
      (he ▸ eq_preimage_inf hj rfl)).1 ?_
    exact (appLE_res j _ _ s).trans (h.trans (appLE_res j _ _ s').symm)
  have : IsReduced X := ⟨fun W ↦ ⟨fun s hs ↦ X.IsSheaf.section_ext fun x hx ↦ by
    obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset hx
    refine ⟨U, hUW, hxU, hinj U hU ?_⟩
    rw [map_zero, map_zero]
    exact ((hs.map _).map _).eq_zero⟩⟩
  have hdense : Dense (Set.range j) := by
    refine dense_iff_inter_open.2 fun W hW ⟨x, hx⟩ ↦ ?_
    obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨W, hW⟩) hx
    by_contra hne
    have hbot : j ⁻¹ᵁ U = ⊥ := eq_bot_iff.2 fun y hy ↦ hne ⟨j y, hUW hy, y, rfl⟩
    have : Subsingleton Γ(Y, j ⁻¹ᵁ U) := by rw [hbot]; infer_instance
    have : Nonempty U := ⟨⟨x, hxU⟩⟩
    exact not_subsingleton Γ(X, U) (hinj U hU).subsingleton
  have : IrreducibleSpace X := by
    have h := (IrreducibleSpace.isIrreducible_univ Y).image j j.continuous.continuousOn
    rw [Set.image_univ] at h
    have h' := h.closure
    rw [hdense.closure_eq] at h'
    exact (irreducibleSpace_def X).2 h'
  exact isIntegral_of_irreducibleSpace_of_isReduced X

private lemma ker_eq_map_of_isPushout {A B C P : CommRingCat.{0}} {α : A ⟶ B} {β : A ⟶ C}
    {γ : B ⟶ P} {δ : C ⟶ P} (h : IsPushout α β γ δ) (hβ : Function.Surjective β) :
    RingHom.ker γ.hom = (RingHom.ker β.hom).map α.hom := by
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_)
  · let J := (RingHom.ker β.hom).map α.hom
    have hJ : RingHom.ker β.hom ≤ RingHom.ker ((Ideal.Quotient.mk J).comp α.hom) := fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
    let ψ : C →+* B ⧸ J := RingHom.liftOfSurjective β.hom hβ ⟨_, hJ⟩
    have w : α ≫ CommRingCat.ofHom (Ideal.Quotient.mk J) = β ≫ CommRingCat.ofHom ψ := by
      ext a
      exact (RingHom.liftOfSurjective_comp_apply β.hom hβ ⟨_, hJ⟩ a).symm
    have := congrArg (fun φ : B ⟶ CommRingCat.of (B ⧸ J) ↦ φ z) (h.inl_desc _ _ w)
    rw [CommRingCat.comp_apply, show γ z = 0 from hz, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this.symm
  · have := congrArg (fun φ : A ⟶ P ↦ φ a) h.w
    simp only [CommRingCat.comp_apply] at this
    rwa [show β a = 0 from ha, map_zero] at this

private lemma ker_app_eq_span {X Z : Scheme.{0}} {A C : CommRingCat.{0}} {β : A ⟶ C}
    (hβ : Function.Surjective β) {c : A} (hc : RingHom.ker β.hom = Ideal.span {c})
    {f : X ⟶ Spec A} {i : Z ⟶ X} {f' : Z ⟶ Spec C} (h : IsPullback i f' f (Spec.map β))
    {U : X.Opens} (hU : IsAffineOpen U) :
    RingHom.ker (i.app U).hom =
      Ideal.span {(X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (f.appTop ((Scheme.ΓSpecIso A).inv c)))} := by
  have hpo := (isIso_pushoutSection_iff h (US := ⊤) (UT := ⊤) (UX := U) (UY := i ⁻¹ᵁ U) le_top
    le_top (by simp)).1 (isIso_pushoutSection_of_isAffineOpen h _ _ _ (isAffineOpen_top _)
      (isAffineOpen_top _) hU)
  have hpo' : IsPushout ((Scheme.ΓSpecIso A).inv ≫ f.appLE ⊤ U le_top) β (i.app U)
      ((Scheme.ΓSpecIso C).inv ≫ f'.appLE ⊤ (i ⁻¹ᵁ U) le_top) := by
    refine hpo.of_iso (Scheme.ΓSpecIso A) (Iso.refl _) (Scheme.ΓSpecIso C) (Iso.refl _)
      (by simp) ?_ (by simp [Scheme.Hom.appLE_eq_app]) (by simp)
    rw [← Scheme.ΓSpecIso_naturality]
    congr 1
  rw [ker_eq_map_of_isPushout hpo' hβ, hc, Ideal.map_span, Set.image_singleton]
  rfl

end PrimeSection

/-! ## DVR model cocycle extension (`existsUnique_isUnit_appLE_eq`) -/

section DvrModel

variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {ϖ : V}
  {H : Scheme.{0}} {f : H ⟶ Spec (.of V)}
  {HK : Scheme.{0}} {j : HK ⟶ H} {fK : HK ⟶ Spec (.of K)}
  {Hs : Scheme.{0}} {i : Hs ⟶ H} {fs : Hs ⟶ Spec (.of (ResidueField V))}

lemma isLocalization_away (hϖ : Irreducible ϖ) : IsLocalization.Away ϖ K := by
  refine (IsLocalization.iff_of_le_of_exists_dvd (Submonoid.powers ϖ) (nonZeroDivisors V)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hϖ.ne_zero) fun a ha ↦ ?_).2 inferInstance
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.ne_zero ha) hϖ
  exact ⟨ϖ ^ n, ⟨n, rfl⟩, hn.dvd⟩

lemma notMem_basicOpen_iff (f : H ⟶ Spec (.of V)) (hϖ : Irreducible ϖ) (x : H) :
    x ∉ H.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of V)).inv ϖ)) ↔ f x = closedPoint V := by
  rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  change ¬ ϖ ∉ (f x).asIdeal ↔ _
  rw [not_not]
  constructor
  · intro h
    refine PrimeSpectrum.ext ((maximalIdeal.isMaximal V).eq_of_le (f x).2.ne_top ?_).symm
    rwa [hϖ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]
  · intro h
    rw [h]
    exact hϖ.not_isUnit

lemma isOpenImmersion_generic
    (hK : IsPullback j fK f (Spec.map (CommRingCat.ofHom (algebraMap V K)))) :
    IsOpenImmersion j := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have := isLocalization_away (K := K) hϖ
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hK.flip
    (IsOpenImmersion.of_isLocalization ϖ)

lemma opensRange_generic (hϖ : Irreducible ϖ) [IsOpenImmersion j]
    (hK : IsPullback j fK f (Spec.map (CommRingCat.ofHom (algebraMap V K)))) :
    j.opensRange = H.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of V)).inv ϖ)) := by
  have := isLocalization_away (K := K) hϖ
  have hr := PrimeSpectrum.localization_away_comap_range K ϖ
  rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨y, rfl⟩
    change f (j y) ∈ (PrimeSpectrum.basicOpen ϖ : Set (PrimeSpectrum V))
    rw [← hr, ← Scheme.Hom.comp_apply, hK.w]
    exact ⟨fK y, rfl⟩
  · obtain ⟨z, hz⟩ : f x ∈ Set.range (PrimeSpectrum.comap (algebraMap V K)) := hr.ge hx
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback hK x z hz.symm
    exact ⟨y, hy⟩

lemma mem_range_special
    (hs : IsPullback i fs f (Spec.map (CommRingCat.ofHom (residue V)))) (x : H) :
    x ∈ Set.range i ↔ f x = closedPoint V := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← Scheme.Hom.comp_apply, hs.w]
    exact PrimeSpectrum.comap_residue V (fs y)
  · intro h
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback hs x (closedPoint _)
      (h.trans (PrimeSpectrum.comap_residue V _).symm)
    exact ⟨y, hy⟩

omit [IsDiscreteValuationRing V] in
private lemma res_mem_nonZeroDivisors (f : H ⟶ Spec (.of V)) [Flat f] {c : V} (hc : c ≠ 0)
    {U : H.Opens} (hU : IsAffineOpen U) :
    H.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (f.appTop ((Scheme.ΓSpecIso (.of V)).inv c)) ∈
      nonZeroDivisors Γ(H, U) := by
  have hf := f.flat_appLE (isAffineOpen_top _) hU le_top
  let := (f.appLE ⊤ U le_top).hom.toAlgebra
  have hc' : (Scheme.ΓSpecIso (.of V)).inv c ≠ 0 :=
    (map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1).2 hc
  have : Module.Flat Γ(Spec (.of V), ⊤) Γ(H, U) := hf
  have := IsSMulRegular.of_flat (S := Γ(H, U)) (IsSMulRegular.of_ne_zero hc')
  exact mem_nonZeroDivisors_iff_left.2 fun z hz ↦ this (hz.trans (smul_zero _).symm)

private lemma notMem_basicOpen_iff_specializes (hϖ : Irreducible ϖ) [IsIntegral Hs]
    (hs : IsPullback i fs f (Spec.map (CommRingCat.ofHom (residue V)))) (x : H) :
    x ∉ H.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of V)).inv ϖ)) ↔ i (genericPoint Hs) ⤳ x := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := (mem_range_special hs x).2 ((notMem_basicOpen_iff f hϖ x).1 h)
    exact ((genericPoint_spec Hs).specializes trivial).map i.continuous
  · intro h hx
    exact (notMem_basicOpen_iff f hϖ _).2 ((mem_range_special hs _).1 ⟨_, rfl⟩)
      (h.mem_open (H.basicOpen _).isOpen hx)

lemma prime_res_generic (hϖ : Irreducible ϖ) [Flat f] [IsIntegral Hs]
    (hs : IsPullback i fs f (Spec.map (CommRingCat.ofHom (residue V)))) (U : H.Opens)
    (hU : IsAffineOpen U) (h : i (genericPoint Hs) ∈ U) :
    Prime (H.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (f.appTop ((Scheme.ΓSpecIso (.of V)).inv ϖ))) := by
  have : Nonempty (i ⁻¹ᵁ U) := ⟨⟨genericPoint Hs, h⟩⟩
  have : Nonempty U := ⟨⟨_, h⟩⟩
  rw [← Ideal.span_singleton_prime
      (nonZeroDivisors.ne_zero (res_mem_nonZeroDivisors f hϖ.ne_zero hU)),
    ← ker_app_eq_span (β := CommRingCat.ofHom (residue V)) residue_surjective
      (ker_residue.trans hϖ.maximalIdeal_eq) hs hU]
  exact RingHom.ker_isPrime _

/-- A flat scheme over a DVR with integral generic fibre is integral. -/
theorem isIntegral_of_generic_fibre [Flat f] [IsIntegral HK]
    (hK : IsPullback j fK f (Spec.map (CommRingCat.ofHom (algebraMap V K)))) : IsIntegral H := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have := isOpenImmersion_generic hK
  exact isIntegral_of_basicOpen (fun U hU ↦ res_mem_nonZeroDivisors f hϖ.ne_zero hU) j
    (opensRange_generic hϖ hK)

/-- At the generic point of an integral special fibre, the stalk of a flat integral model
is a DVR and the base uniformizer remains a uniformizer. -/
theorem isDiscreteValuationRing_stalk_generic (hϖ : Irreducible ϖ) [Flat f]
    [LocallyOfFiniteType f] [IsIntegral H] [IsIntegral Hs]
    (hs : IsPullback i fs f (Spec.map (CommRingCat.ofHom (residue V)))) :
    IsDiscreteValuationRing (H.presheaf.stalk (i (genericPoint Hs))) ∧
      Irreducible (H.presheaf.germ ⊤ (i (genericPoint Hs)) trivial (f.appTop ((Scheme.ΓSpecIso (.of V)).inv ϖ))) := by
  have : IsLocallyNoetherian H := LocallyOfFiniteType.isLocallyNoetherian f
  exact isDiscreteValuationRing_stalk (notMem_basicOpen_iff_specializes hϖ hs) (prime_res_generic hϖ hs)

/-- A nonzero section of a line on a flat integral DVR model admits an integral
normalization which is a unit at the generic point of the special fibre.
Horizontal zeros of the section are allowed. -/
theorem exists_section_unit_at_generic_special [Flat f] [LocallyOfFiniteType f]
    [IsIntegral H] [IsIntegral Hs]
    (hs : IsPullback i fs f (Spec.map (CommRingCat.ofHom (residue V))))
    {ι : Type} (L : LineBundle H ι) (v : Sec L) {b : ι} (hv : v.f b ≠ 0) :
    ∃ (w : Sec L) (a : ι), i (genericPoint Hs) ∈ H.basicOpen (w.f a) := by
  have : IsLocallyNoetherian H := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  let t := f.appTop ((Scheme.ΓSpecIso (.of V)).inv ϖ)
  let D := H.basicOpen t
  let η := i (genericPoint Hs)
  obtain ⟨a, ha⟩ := L.isOpenCover.exists_mem η
  obtain ⟨τ, hτ⟩ := exists_unit_eq_res t
  let r (j : ι) : Γ(H, L.opens j ⊓ D) :=
    H.presheaf.map (homOfLE inf_le_left).op (v.f j)
  have compat (j k : ι) :
      H.presheaf.map (homOfLE (inf_le_inf_right D inf_le_left)).op (r j) =
        H.presheaf.map (homOfLE (inf_le_left : L.opens j ⊓ L.opens k ⊓ D ≤ L.opens j ⊓ L.opens k)).op
          (transUnit L j k).val * H.presheaf.map (homOfLE (inf_le_inf_right D inf_le_right)).op (r k) := by
    change rs H _ (rs H _ (v.f j)) = rs H _ _ * rs H _ (rs H _ (v.f k))
    simpa only [map_mul, rs_rs] using congrArg
      (rs H (inf_le_left : L.opens j ⊓ L.opens k ⊓ D ≤ _)) (v.compat j k)
  have hn (h : genericPoint H ∈ L.opens a ⊓ D) :
      H.presheaf.germ _ _ h (r a) ≠ 0 := by
    have hb : genericPoint H ∈ L.opens b := H.basicOpen_le _ (genericPoint_mem_basicOpen hv)
    have g := germ_eq_mul_germ compat (a := b) (b := a) ⟨hb,h.2⟩ h
    intro zero
    rw [zero, mul_zero] at g
    change H.presheaf.germ _ _ _ (H.presheaf.map _ (v.f b)) = 0 at g
    rw [germ_res] at g
    exact hv ((germ_injective_of_isIntegral H _ hb) (g.trans (map_zero _).symm))
  obtain ⟨_, w, hw, hc, _⟩ := exists_zpow_mul_normalized (notMem_basicOpen_iff_specializes hϖ hs)
    (prime_res_generic hϖ hs) ha τ hτ compat hn
  exact ⟨⟨w,hc⟩,a,hw⟩

/-- **Unique extension of a compatible unit cocycle from the generic fibre of a DVR model:**
if `f : H ⟶ Spec V` is flat and locally of finite type with integral generic fibre `H_K` and
integral special fibre `H_s`, and `r` is a compatible family of units on `{U_a ∩ H_K}` whose
pullback along a section `e_K` extends to a unit along `e : Spec V ⟶ H`, then `r` extends uniquely
to a compatible family of units on `{U_a}`. -/
theorem existsUnique_isUnit_appLE_eq [Flat f] [LocallyOfFiniteType f] [IsIntegral HK] [IsIntegral Hs]
    (hK : IsPullback j fK f (Spec.map (CommRingCat.ofHom (algebraMap V K))))
    (hs : IsPullback i fs f (Spec.map (CommRingCat.ofHom (residue V))))
    {ι : Type} {U : ι → H.Opens} {g : ∀ a b, Γ(H, U a ⊓ U b)} {W : ι → HK.Opens}
    (hW : ∀ a, W a = j ⁻¹ᵁ U a) (hU : ∀ x : H, ∃ a, x ∈ U a) (hg : ∀ a b, IsUnit (g a b))
    {r : ∀ a, Γ(HK, W a)}
    (hr : ∀ a b, HK.presheaf.map (homOfLE inf_le_left).op (r a) =
      j.appLE (U a ⊓ U b) (W a ⊓ W b) (inf_le_inf (hW a).le (hW b).le) (g a b) *
        HK.presheaf.map (homOfLE inf_le_right).op (r b))
    (hru : ∀ a, IsUnit (r a)) {e : Spec (.of V) ⟶ H} (he : e ≫ f = 𝟙 _)
    {eK : Spec (.of K) ⟶ HK} (heK : eK ≫ j = Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ e)
    {a₀ : ι} {A : (Spec (.of V)).Opens} (hyA : closedPoint V ∈ A) (hA : A ≤ e ⁻¹ᵁ U a₀)
    {A' : (Spec (.of K)).Opens} (hA' : A' = Spec.map (CommRingCat.ofHom (algebraMap V K)) ⁻¹ᵁ A)
    (hA'' : A' ≤ eK ⁻¹ᵁ W a₀) {u : Γ(Spec (.of V), A)} (hu : IsUnit u)
    (hur : (Spec.map (CommRingCat.ofHom (algebraMap V K))).appLE A A' hA'.le u =
      eK.appLE (W a₀) A' hA'' (r a₀)) :
    ∃! s : ∀ a, Γ(H, U a), (∀ a, IsUnit (s a)) ∧
      (∀ a b, H.presheaf.map (homOfLE inf_le_left).op (s a) =
        g a b * H.presheaf.map (homOfLE inf_le_right).op (s b)) ∧
      ∀ a, j.appLE (U a) (W a) (hW a).le (s a) = r a := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have := isOpenImmersion_generic hK
  have : IsIntegral H := isIntegral_of_generic_fibre hK
  have : IsLocallyNoetherian H := LocallyOfFiniteType.isLocallyNoetherian f
  have := isLocalization_away (K := K) hϖ
  have := IsOpenImmersion.of_isLocalization (S := K) ϖ
  refine existsUnique_of_exists_of_unique
    (exists_isUnit_appLE_eq (notMem_basicOpen_iff_specializes hϖ hs)
      (prime_res_generic hϖ hs) (opensRange_generic hϖ hK) hW hU hg hr hru e
      (Spec.map (CommRingCat.ofHom (algebraMap V K))) eK heK ?_ hyA hA hA' hA'' hu hur)
    fun s s' h h' ↦ funext fun a ↦ appLE_injective j (hW a) ((h.2.2 a).trans (h'.2.2 a).symm)
  rw [notMem_basicOpen_iff f hϖ, ← Scheme.Hom.comp_apply, he]
  rfl

end DvrModel

end New.CubePerf.DvrExt
