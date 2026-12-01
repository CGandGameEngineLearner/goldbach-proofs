import Lib.ClassField.Global.RayClassGroup
import New.Congruences.BrumerStark.DivisorAction
import New.Congruences.FirstOrder.DyadicRayClassModule
import New.Congruences.FirstOrder.LayerCharsFiniteness

/-!
# Global Class Field Theory Duality on Cyclotomic Layers (`Nodes D1 + D2`)

Connects the Galois character modules `New.OddPart.layerChars` and `New.OddPart.layerCharsMinus`
of `OddClasses.lean` / `TrianglePrimes.lean` / `DyadicRayClassModule.lean` canonically and
`Gal(H_b / E⁺)`-equivariantly to the duals of the `S`-localized `T`-ray class groups `Cl_S^T(H_b)`
of the cyclotomic layer field `H_b = layerField ℓ E b = E(μ_{ℓ^b})`, using
`New.cftRayClassDualEquiv` (`Lib/ClassField/Global/RayClassGroup.lean`).

## Main definitions and results

* **Layer-field instances & places:**
  - `New.OddPart.embeddedNumberField_layerField`, `New.OddPart.isTotallyComplex_layerField`,
    `New.OddPart.isClosed_layerKer`;
  - `New.OddPart.layerPlacesAbove ℓ E b 𝔮`: finite set of places of `H_b` above `𝔮 : FinPlace E⁺`.
* **Galois action on `H_b`, finite ideles, and `IdeleRayClassGroup` (`Gal(H_b / E⁺)`):**
  - `New.OddPart.twistAutLayerField g ε : layerField ℓ E b ≃+* layerField ℓ E b`;
  - `New.OddPart.twistIdeleAut g ε : (𝔸f (layerField ℓ E b))ˣ ≃* (𝔸f (layerField ℓ E b))ˣ`;
  - `New.OddPart.artinMap_twistIdeleAut`: exact Artin equivariance
    `artinMap (twistIdeleAut g ε a) = twistConj g ε (artinMap a)`;
  - `New.OddPart.twistRayClassAut`, `New.OddPart.galRayClassAut`, `New.OddPart.starRayClassAut`,
    `New.OddPart.rayClassDualMinus`.
* **Bridge to `New.BrumerStark` (`RayClassDivisors.lean` / `BurnsSequence.lean`):**
  - `New.OddPart.ideleRayClassGroupEmptyEquivBrumerStark`: canonical additive isomorphism
    `Additive (New.IdeleRayClassGroup H ∅ S') ≃+ (New.BrumerStark.divisorsOff H S' ⧸ New.BrumerStark.principalDivisors H S')`.
* **Node D1 (`StrongBrumerStarkStatement`, Dasgupta–Kakde Thm 1.3):**
  - `New.OddPart.layerCharsMinus_inertiaAwayFrom_equiv`: canonical `O`-linear isomorphism
    `layerCharsMinus (inertiaAwayFrom_star 𝔮) ≃ₗ[O] rayClassDualMinus O b B ∅ (layerPlacesAbove ℓ E b 𝔮)`
    intertwining `layerMinusConj g` with precomposition by `galRayClassAut g⁻¹`
    (`layerCharsMinus_inertiaAwayFrom_equiv_conj`), and `layerCharsMinus_inertiaAwayFrom_equiv_brumerStark`
    identifying it directly with minus-part characters on `New.BrumerStark.divisorsOff / principalDivisors`.
* **Node D2 (`LocalizedAnnihilationStatement`, DKSW Thm 1.2):**
  - `New.OddPart.layerCharsMinus_splitInertia_equiv`: canonical `O`-linear isomorphism
    `layerCharsMinus (splitInertia_star ℓ E) ≃ₗ[O] rayClassDualMinus O b B (New.placesDividing H_b ℓ) ∅`
    intertwining `layerClassInvAct` with `twistRayClassAut` (`layerCharsMinus_splitInertia_equiv_layerClassInvAct`).
* **Node D2-ray (`RayLocalizedAnnihilationStatement`, `DyadicRayClassModule.lean` & `RitterWeissIdeles.lean`):**
  - `New.OddPart.layerCharsMinus_raySplitInertia_equiv`: canonical `O`-linear isomorphism
    `layerCharsMinus (raySplitInertia_star ℓ 𝔮) ≃ₗ[O] rayClassDualMinus O b B (New.placesDividing H_b ℓ) (layerPlacesAbove ℓ E b 𝔮)`
    intertwining `layerClassInvAct` with `twistRayClassAut` (`layerCharsMinus_raySplitInertia_equiv_layerClassInvAct`).
-/

noncomputable section

open IsDedekindDomain NumberField Set Subgroup Units FiniteAdeleRing QuotientGroup
open scoped Pointwise

namespace New.OddPart

/-! ## Section 1: Layer-field instances, places above `𝔮`, and torsion of `QuotSpan` -/

section LayerSetup

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω]

instance embeddedNumberField_layerField (b : ℕ) :
    New.EmbeddedNumberField (layerField ℓ E b) := {}

instance isClosed_layerKer (b : ℕ) :
    IsClosed (New.OddPart.layerKer ℓ E b : Set Gal(New.Ω / E)) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_layerKer b).out

instance isTotallyComplex_layerField (b : ℕ) :
    NumberField.IsTotallyComplex (layerField ℓ E b) := by
  refine ⟨fun w ↦ ?_⟩
  rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
  intro hw
  let φE : E →+* ℂ := w.embedding.comp (algebraMap E (layerField ℓ E b))
  have hrealE : (NumberField.InfinitePlace.mk φE).IsReal := by
    rw [NumberField.InfinitePlace.isReal_mk_iff]
    ext x
    have hw' : NumberField.ComplexEmbedding.IsReal w.embedding :=
      (NumberField.InfinitePlace.isReal_iff).1 hw
    have hconj := congrArg (fun f : layerField ℓ E b →+* ℂ ↦ f (algebraMap E (layerField ℓ E b) x)) hw'
    simpa [φE] using hconj
  exact (NumberField.InfinitePlace.not_isReal_iff_isComplex.2
    (NumberField.IsTotallyComplex.isComplex (NumberField.InfinitePlace.mk φE))) hrealE

/-- The finite places of `H_b = layerField ℓ E b` lying above a prime `𝔮` of `E⁺`. -/
def layerPlacesAbove (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] (b : ℕ) (𝔮 : FinPlace (maximalRealSubfield E)) :
    Set (FinPlace (layerField ℓ E b)) :=
  {w | (w.below E).below (maximalRealSubfield E) = 𝔮}

lemma finite_layerPlacesAbove (b : ℕ) (𝔮 : FinPlace (maximalRealSubfield E)) :
    (layerPlacesAbove ℓ E b 𝔮).Finite := by
  have hbelowE : ∀ w : FinPlace (layerField ℓ E b),
      (w.below E).below (maximalRealSubfield E) =
        w.comap ((algebraMap E (layerField ℓ E b)).comp (algebraMap (maximalRealSubfield E) E)) := by
    intro w
    apply HeightOneSpectrum.ext
    ext x
    rfl
  let f : maximalRealSubfield E →+* layerField ℓ E b :=
    (algebraMap E (layerField ℓ E b)).comp (algebraMap (maximalRealSubfield E) E)
  have hset : layerPlacesAbove ℓ E b 𝔮 = FinPlace.comap f ⁻¹' {𝔮} := by
    ext w
    simp [layerPlacesAbove, hbelowE, f]
  rw [hset]
  have hmem : (FinPlace.comap f ⁻¹' {𝔮})ᶜ ∈ Filter.cofinite := by
    simpa [Set.preimage_compl] using
      New.tendsto_place_comap_cofinite f (Set.finite_singleton 𝔮).compl_mem_cofinite
  exact Filter.mem_cofinite.1 hmem |> fun h ↦ by rwa [compl_compl] at h

lemma layerPlacesAbove_not_dvd {b : ℕ} {𝔮 : FinPlace (maximalRealSubfield E)}
    (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal) :
    ∀ w ∈ layerPlacesAbove ℓ E b 𝔮, (ℓ : 𝓞 (layerField ℓ E b)) ∉ w.asIdeal := by
  intro w hw hmem
  apply h𝔮
  rw [← hw]
  change algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) (ℓ : 𝓞 (maximalRealSubfield E)) ∈
    (w.below E).asIdeal
  change algebraMap (𝓞 E) (𝓞 (layerField ℓ E b))
    (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) (ℓ : 𝓞 (maximalRealSubfield E))) ∈ w.asIdeal
  simpa only [map_natCast] using hmem

lemma disjoint_placesDividing_layerPlacesAbove {b : ℕ} {𝔮 : FinPlace (maximalRealSubfield E)}
    (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal) :
    Disjoint (New.placesDividing (layerField ℓ E b) ℓ) (layerPlacesAbove ℓ E b 𝔮) :=
  Set.disjoint_left.2 fun w hwℓ hwq ↦ layerPlacesAbove_not_dvd h𝔮 w hwq hwℓ

lemma quotSpan_pow_nsmul_eq_zero {O : Type} [CommRing O] (m B : ℕ)
    (x : Unit → New.QuotSpan ((m : O) ^ B)) : (m ^ B) • x = 0 := by
  funext u
  change (m ^ B) • x u = 0
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x u)
  rw [← hr, ← map_nsmul, Ideal.Quotient.eq_zero_iff_mem]
  rw [nsmul_eq_mul, Nat.cast_pow]
  exact Ideal.mul_mem_right r _ (Ideal.subset_span (Set.mem_singleton _))

end LayerSetup

/-! ## Section 2: Bridge between `New.IdeleRayClassGroup H ∅ S'` and `New.BrumerStark` -/

section BrumerStarkBridge

variable {H : Type*} [Field H] [NumberField H]

/-- Canonical additive equivalence between `New.DivisorsOff H (∅ ∪ S')` and
`New.BrumerStark.divisorsOff H S'`. -/
private def divisorsOffEquivBrumerStark (S' : Set (FinPlace H)) :
    New.DivisorsOff H (∅ ∪ S') ≃+ New.BrumerStark.divisorsOff H S' where
  toFun D := ⟨Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩ D, fun w hw ↦ by
    by_contra hne
    have hmem : w ∈ (Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩ D).support :=
      Finsupp.mem_support_iff.2 hne
    rw [Finsupp.support_embDomain] at hmem
    obtain ⟨v, _, hv⟩ := Finset.mem_map.1 hmem
    have hv' : v.1 = w := hv
    exact v.2 (Or.inr (hv' ▸ hw))⟩
  invFun d :=
    Finsupp.ofSupportFinite (fun w : ↥(∅ ∪ S')ᶜ ↦ d.1 w.1) <|
      (d.1.support.finite_toSet.preimage Subtype.val_injective.injOn).subset fun w hw ↦ by
        simpa [Finsupp.mem_support_iff] using hw
  left_inv D := by
    ext ⟨w, hw⟩
    change (Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩ D) w = D ⟨w, hw⟩
    exact Finsupp.embDomain_apply_self _ D ⟨w, hw⟩
  right_inv d := by
    apply Subtype.ext
    ext w
    by_cases hw : w ∈ S'
    · have h0 : d.1 w = 0 := d.2 w hw
      rw [h0]
      change (Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩ _) w = 0
      rw [Finsupp.embDomain_of_notMem_range]
      rintro ⟨⟨v, hv⟩, rfl⟩
      exact hv (Or.inr hw)
    · have hw' : w ∈ (∅ ∪ S')ᶜ := by simp [hw]
      change (Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩ _) w = d.1 w
      have := Finsupp.embDomain_apply_self ⟨Subtype.val, Subtype.val_injective⟩
        (Finsupp.ofSupportFinite (fun u : ↥(∅ ∪ S')ᶜ ↦ d.1 u.1)
          ((d.1.support.finite_toSet.preimage Subtype.val_injective.injOn).subset fun u hu ↦ by
            simpa [Finsupp.mem_support_iff] using hu)) ⟨w, hw'⟩
      simpa [Finsupp.ofSupportFinite_coe] using this
  map_add' D₁ D₂ := by
    apply Subtype.ext
    ext w
    change (Finsupp.embDomain _ (D₁ + D₂)) w = _
    simp [Finsupp.embDomain_add]

lemma ordAt_eq_brumerStark_ordAt (w : FinPlace H) (x : Hˣ) :
    New.ordAt H w (Additive.ofMul x) = New.BrumerStark.ordAt H w (Additive.ofMul x) := by
  change -WithZero.log (w.valuation H (x : H)) =
    -Multiplicative.toAdd (w.valuationOfNeZero (K := H) x)
  congr 1
  have hval : w.valuation H (x : H) =
      WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero (K := H) x)) := by
    rw [← w.valuationOfNeZero_eq x]
    exact congrArg WithZero.coe (ofAdd_toAdd (w.valuationOfNeZero (K := H) x)).symm
  rw [hval, WithZero.log_exp]

private lemma map_principalDivisorOff_eq_brumerStark (S' : Set (FinPlace H)) :
    (New.principalDivisorOff H ∅ S').range.map (divisorsOffEquivBrumerStark S').toAddMonoidHom =
      New.BrumerStark.principalDivisors H S' := by
  ext d
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, New.BrumerStark.principalDivisors]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    let x' : New.BrumerStark.smoothUnits H S' := ⟨x.toMul.1, fun w hw ↦ x.toMul.2 w hw⟩
    refine ⟨Additive.ofMul x', ?_⟩
    apply Subtype.ext
    ext w
    change (New.BrumerStark.divMap H S' (Additive.ofMul x')) w =
      (Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩
        (New.principalDivisorOff H ∅ S' x)) w
    rw [New.BrumerStark.divMap_apply]
    by_cases hw : w ∈ S'
    · rw [New.BrumerStark.ordAt_eq_zero_of_mem x' hw,
        Finsupp.embDomain_of_notMem_range]
      rintro ⟨⟨v, hv⟩, rfl⟩
      exact hv (Or.inr hw)
    · have hw' : w ∈ (∅ ∪ S')ᶜ := by simp [hw]
      have hself := Finsupp.embDomain_apply_self ⟨Subtype.val, Subtype.val_injective⟩
        (New.principalDivisorOff H ∅ S' x) ⟨w, hw'⟩
      change New.BrumerStark.ordAt H w (Additive.ofMul x.toMul.1) =
        (Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩
          (New.principalDivisorOff H ∅ S' x)) ((⟨Subtype.val, Subtype.val_injective⟩ : ↥(∅ ∪ S')ᶜ ↪ _) ⟨w, hw'⟩)
      rw [hself]
      exact (ordAt_eq_brumerStark_ordAt w x.toMul.1).symm
  · rintro ⟨x, hx⟩
    let x' : New.smoothUnits H S' := ⟨x.toMul.1, fun w hw ↦ x.toMul.2 w hw⟩
    refine ⟨New.principalDivisorOff H ∅ S' (Additive.ofMul x'),
      ⟨Additive.ofMul x', rfl⟩, ?_⟩
    rw [← hx]
    apply Subtype.ext
    ext w
    change (Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩
      (New.principalDivisorOff H ∅ S' (Additive.ofMul x'))) w =
      (New.BrumerStark.divMap H S' (Additive.ofMul x.toMul)) w
    rw [New.BrumerStark.divMap_apply]
    by_cases hw : w ∈ S'
    · rw [New.BrumerStark.ordAt_eq_zero_of_mem x.toMul hw, Finsupp.embDomain_of_notMem_range]
      rintro ⟨⟨v, hv⟩, rfl⟩
      exact hv (Or.inr hw)
    · have hw' : w ∈ (∅ ∪ S')ᶜ := by simp [hw]
      have hself := Finsupp.embDomain_apply_self ⟨Subtype.val, Subtype.val_injective⟩
        (New.principalDivisorOff H ∅ S' (Additive.ofMul x')) ⟨w, hw'⟩
      change (Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩
        (New.principalDivisorOff H ∅ S' (Additive.ofMul x')))
        ((⟨Subtype.val, Subtype.val_injective⟩ : ↥(∅ ∪ S')ᶜ ↪ _) ⟨w, hw'⟩) = _
      rw [hself, New.principalDivisorOff_apply ∅ S' x' ⟨w, hw'⟩, ordAt_eq_brumerStark_ordAt]

/-- **Direct bridge to `New.BrumerStark` (`RayClassDivisors.lean` / `BurnsSequence.lean`):**
canonical additive isomorphism between `Additive (New.IdeleRayClassGroup H ∅ S')` and
`New.BrumerStark.divisorsOff H S' ⧸ New.BrumerStark.principalDivisors H S'` for any finite `S'`. -/
def ideleRayClassGroupEmptyEquivBrumerStark {S' : Set (FinPlace H)} (hS' : S'.Finite) :
    Additive (New.IdeleRayClassGroup H ∅ S') ≃+
      (New.BrumerStark.divisorsOff H S' ⧸ New.BrumerStark.principalDivisors H S') := by
  let e := divisorsOffEquivBrumerStark S'
  have hmap := map_principalDivisorOff_eq_brumerStark S'
  let qEquiv : New.IdealRayClassGroup H ∅ S' ≃+
      (New.BrumerStark.divisorsOff H S' ⧸ New.BrumerStark.principalDivisors H S') :=
    { toFun := QuotientAddGroup.map (New.principalDivisorOff H ∅ S').range
        (New.BrumerStark.principalDivisors H S') e.toAddMonoidHom
        (by
          intro x hx
          rw [← hmap]
          exact ⟨x, hx, rfl⟩)
      invFun := QuotientAddGroup.map (New.BrumerStark.principalDivisors H S')
        (New.principalDivisorOff H ∅ S').range e.symm.toAddMonoidHom
        (by
          intro y hy
          rw [← hmap] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          simpa [e] using hx)
      left_inv := fun q ↦ by
        obtain ⟨D, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        change QuotientAddGroup.mk (e.symm (e D)) = QuotientAddGroup.mk D
        simp
      right_inv := fun q ↦ by
        obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        change QuotientAddGroup.mk (e (e.symm d)) = QuotientAddGroup.mk d
        simp
      map_add' := fun _ _ ↦ map_add _ _ _ }
  exact (New.ideleRayClassGroupEquivIdeal hS' (Set.empty_disjoint S')).trans qEquiv

/-- Finiteness of `New.BrumerStark`'s ray class group `divisorsOff H S' ⧸ principalDivisors H S'`
for any finite set of primes `S'`. -/
theorem finite_brumerStark_rayClassGroup {S' : Set (FinPlace H)} (hS' : S'.Finite) :
    Finite (New.BrumerStark.divisorsOff H S' ⧸ New.BrumerStark.principalDivisors H S') :=
  let _ := New.finite_ideleRayClassGroup (K := H) (S := ∅) hS'
  Finite.of_equiv (Additive (New.IdeleRayClassGroup H ∅ S'))
    (ideleRayClassGroupEmptyEquivBrumerStark hS').toEquiv

omit [NumberField H] in
/-- For a ring automorphism `σ : H ≃+* H` (acting via `RingAut H`), `FinPlace.comap σ` is the
inverse of `New.BrumerStark.primeAct σ`. -/
lemma primeAct_ringAut_comap (σ : H ≃+* H) (w : FinPlace H) :
    FinPlace.comap σ.toRingHom (New.BrumerStark.primeAct (H := H) (G := H ≃+* H) σ w) = w := by
  apply HeightOneSpectrum.ext
  ext x
  rw [FinPlace.mem_comap, New.BrumerStark.mem_primeAct]
  have hcancel : (New.BrumerStark.intEquiv (G := H ≃+* H) σ).symm
      (NumberField.RingOfIntegers.mapRingHom σ.toRingHom x) = x := by
    apply Subtype.ext
    change (((New.BrumerStark.intEquiv (G := H ≃+* H) σ).symm
      (NumberField.RingOfIntegers.mapRingHom σ.toRingHom x) : 𝓞 H) : H) = x.1
    rw [New.BrumerStark.coe_intEquiv_symm]
    exact σ.symm_apply_apply x.1
  exact Iff.of_eq (congrArg (· ∈ w.asIdeal) hcancel)

omit [NumberField H] in
lemma comap_ringAut_eq_primeAct_symm (σ : H ≃+* H) (w : FinPlace H) :
    FinPlace.comap σ.toRingHom w = New.BrumerStark.primeAct (H := H) (G := H ≃+* H) σ⁻¹ w := by
  have h1 : New.BrumerStark.primeAct (H := H) (G := H ≃+* H) σ (FinPlace.comap σ.toRingHom w) = w := by
    apply HeightOneSpectrum.ext
    ext x
    rw [New.BrumerStark.mem_primeAct, FinPlace.mem_comap]
    have heq : NumberField.RingOfIntegers.mapRingHom σ.toRingHom
        ((New.BrumerStark.intEquiv (G := H ≃+* H) σ).symm x) = x := by
      apply NumberField.RingOfIntegers.coe_injective
      change σ (((New.BrumerStark.intEquiv (G := H ≃+* H) σ).symm x : 𝓞 H) : H) = x.1
      rw [New.BrumerStark.coe_intEquiv_symm]
      exact σ.apply_symm_apply x.1
    exact Iff.of_eq (congrArg (· ∈ w.asIdeal) heq)
  have h := congrArg (New.BrumerStark.primeAct (H := H) (G := H ≃+* H) σ⁻¹) h1
  rwa [New.BrumerStark.primeAct_inv_apply] at h

omit [NumberField H] in
private lemma divAct_mem_divisorsOff_of_stable (σ : H ≃+* H) {S' : Set (FinPlace H)}
    (hS' : ∀ w : FinPlace H, w ∈ S' ↔ w.comap σ.toRingHom ∈ S')
    {d : HeightOneSpectrum (𝓞 H) →₀ ℤ} (hd : d ∈ New.BrumerStark.divisorsOff H S') :
    New.BrumerStark.divAct (G := H ≃+* H) σ d ∈ New.BrumerStark.divisorsOff H S' := by
  intro w hw
  have h1 : w = New.BrumerStark.primeAct (G := H ≃+* H) σ
      (New.BrumerStark.primeAct (G := H ≃+* H) σ⁻¹ w) :=
    (New.BrumerStark.primeAct_apply_inv (G := H ≃+* H) σ w).symm
  rw [h1, New.BrumerStark.divAct_apply]
  rw [← comap_ringAut_eq_primeAct_symm σ w]
  exact hd _ ((hS' w).1 hw)

omit [NumberField H] in
private lemma divAct_symm_mem_divisorsOff_of_stable (σ : H ≃+* H) {S' : Set (FinPlace H)}
    (hS' : ∀ w : FinPlace H, w ∈ S' ↔ w.comap σ.toRingHom ∈ S')
    {d : HeightOneSpectrum (𝓞 H) →₀ ℤ} (hd : d ∈ New.BrumerStark.divisorsOff H S') :
    New.BrumerStark.divAct (G := H ≃+* H) σ⁻¹ d ∈ New.BrumerStark.divisorsOff H S' := by
  intro w hw
  have h1 : w = New.BrumerStark.primeAct (G := H ≃+* H) σ⁻¹
      (New.BrumerStark.primeAct (G := H ≃+* H) σ w) :=
    (New.BrumerStark.primeAct_inv_apply (G := H ≃+* H) σ w).symm
  rw [h1, New.BrumerStark.divAct_apply]
  refine hd _ ((hS' _).2 ?_)
  rwa [primeAct_ringAut_comap]

private lemma divAct_mem_principalDivisors_of_stable (σ : H ≃+* H) {S' : Set (FinPlace H)}
    (hS' : ∀ w : FinPlace H, w ∈ S' ↔ w.comap σ.toRingHom ∈ S')
    {d : New.BrumerStark.divisorsOff H S'} (hd : d ∈ New.BrumerStark.principalDivisors H S') :
    (⟨New.BrumerStark.divAct (G := H ≃+* H) σ d.1,
      divAct_mem_divisorsOff_of_stable σ hS' d.2⟩ : New.BrumerStark.divisorsOff H S') ∈
      New.BrumerStark.principalDivisors H S' := by
  obtain ⟨α, hα⟩ := hd
  have hα_smooth : Units.map σ.toMonoidHom α.toMul.1 ∈ New.BrumerStark.smoothUnits H S' := by
    intro w hw
    have hw' : New.BrumerStark.primeAct (G := H ≃+* H) σ⁻¹ w ∈ S' := by
      rw [← comap_ringAut_eq_primeAct_symm σ w]
      exact (hS' w).1 hw
    have hval := New.BrumerStark.valuation_primeAct (G := H ≃+* H) σ
      (New.BrumerStark.primeAct (G := H ≃+* H) σ⁻¹ w) (((α.toMul.1 : Hˣ) : H) - 1)
    rw [New.BrumerStark.primeAct_apply_inv] at hval
    have hsmul : σ • (((α.toMul.1 : Hˣ) : H) - 1) =
        ((Units.map σ.toMonoidHom α.toMul.1 : Hˣ) : H) - 1 := by
      change σ ((α.toMul.1 : H) - 1) = σ (α.toMul.1 : H) - 1
      rw [map_sub, map_one]
    rw [← hsmul, hval]
    exact α.toMul.2 _ hw'
  refine ⟨Additive.ofMul ⟨Units.map σ.toMonoidHom α.toMul.1, hα_smooth⟩, ?_⟩
  apply Subtype.ext
  rw [← hα]
  ext w
  change New.BrumerStark.ordAt H w (Additive.ofMul (Units.map σ.toMonoidHom α.toMul.1)) =
    New.BrumerStark.divAct (G := H ≃+* H) σ (New.BrumerStark.divMap H S' α) w
  have h1 : w = New.BrumerStark.primeAct (G := H ≃+* H) σ
      (New.BrumerStark.primeAct (G := H ≃+* H) σ⁻¹ w) :=
    (New.BrumerStark.primeAct_apply_inv (G := H ≃+* H) σ w).symm
  rw [h1, New.BrumerStark.divAct_apply]
  change New.BrumerStark.ordAt H (New.BrumerStark.primeAct (G := H ≃+* H) σ
      (New.BrumerStark.primeAct (G := H ≃+* H) σ⁻¹ w))
      (Additive.ofMul (Units.map σ.toMonoidHom α.toMul.1)) =
    New.BrumerStark.ordAt H (New.BrumerStark.primeAct (G := H ≃+* H) σ⁻¹ w)
      (Additive.ofMul α.toMul.1)
  exact New.BrumerStark.ordAt_primeAct (G := H ≃+* H) σ _ α.toMul.1

private lemma divAct_symm_mem_principalDivisors_of_stable (σ : H ≃+* H) {S' : Set (FinPlace H)}
    (hS' : ∀ w : FinPlace H, w ∈ S' ↔ w.comap σ.toRingHom ∈ S')
    {d : New.BrumerStark.divisorsOff H S'} (hd : d ∈ New.BrumerStark.principalDivisors H S') :
    (⟨New.BrumerStark.divAct (G := H ≃+* H) σ⁻¹ d.1,
      divAct_symm_mem_divisorsOff_of_stable σ hS' d.2⟩ : New.BrumerStark.divisorsOff H S') ∈
      New.BrumerStark.principalDivisors H S' := by
  have hS'_inv : ∀ w : FinPlace H, w ∈ S' ↔ w.comap σ.symm.toRingHom ∈ S' := by
    intro w
    have hcomp : (w.comap σ.symm.toRingHom).comap σ.toRingHom = w := by
      apply HeightOneSpectrum.ext
      ext x
      rw [FinPlace.mem_comap, FinPlace.mem_comap]
      have hx : NumberField.RingOfIntegers.mapRingHom σ.symm.toRingHom
          (NumberField.RingOfIntegers.mapRingHom σ.toRingHom x) = x := by
        apply Subtype.ext; exact σ.symm_apply_apply x.1
      exact Iff.of_eq (congrArg (· ∈ w.asIdeal) hx)
    have := hS' (w.comap σ.symm.toRingHom)
    rw [hcomp] at this
    exact this.symm
  exact divAct_mem_principalDivisors_of_stable σ.symm hS'_inv hd

/-- Induced `New.BrumerStark.divAct` automorphism on the ray class quotient
`divisorsOff H S' ⧸ principalDivisors H S'` for any `σ : H ≃+* H` stabilizing `S'`. -/
def brumerStarkRayClassAut (σ : H ≃+* H) {S' : Set (FinPlace H)}
    (hS' : ∀ w : FinPlace H, w ∈ S' ↔ w.comap σ.toRingHom ∈ S') :
    (New.BrumerStark.divisorsOff H S' ⧸ New.BrumerStark.principalDivisors H S') ≃+
      (New.BrumerStark.divisorsOff H S' ⧸ New.BrumerStark.principalDivisors H S') := by
  let f : New.BrumerStark.divisorsOff H S' →+ New.BrumerStark.divisorsOff H S' :=
    { toFun := fun d ↦ ⟨New.BrumerStark.divAct (G := H ≃+* H) σ d.1,
        divAct_mem_divisorsOff_of_stable σ hS' d.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let g : New.BrumerStark.divisorsOff H S' →+ New.BrumerStark.divisorsOff H S' :=
    { toFun := fun d ↦ ⟨New.BrumerStark.divAct (G := H ≃+* H) σ⁻¹ d.1,
        divAct_symm_mem_divisorsOff_of_stable σ hS' d.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hgf (d : New.BrumerStark.divisorsOff H S') : g (f d) = d := by
    apply Subtype.ext
    ext w
    have h1 : w = New.BrumerStark.primeAct (G := H ≃+* H) σ⁻¹
        (New.BrumerStark.primeAct (G := H ≃+* H) σ w) :=
      (New.BrumerStark.primeAct_inv_apply (G := H ≃+* H) σ w).symm
    conv_lhs => rw [h1]
    change New.BrumerStark.divAct (G := H ≃+* H) σ⁻¹
      (New.BrumerStark.divAct (G := H ≃+* H) σ d.1)
      (New.BrumerStark.primeAct (G := H ≃+* H) σ⁻¹
        (New.BrumerStark.primeAct (G := H ≃+* H) σ w)) = d.1 w
    rw [New.BrumerStark.divAct_apply, New.BrumerStark.divAct_apply]
  have hfg (d : New.BrumerStark.divisorsOff H S') : f (g d) = d := by
    apply Subtype.ext
    ext w
    have h1 : w = New.BrumerStark.primeAct (G := H ≃+* H) σ
        (New.BrumerStark.primeAct (G := H ≃+* H) σ⁻¹ w) :=
      (New.BrumerStark.primeAct_apply_inv (G := H ≃+* H) σ w).symm
    conv_lhs => rw [h1]
    change New.BrumerStark.divAct (G := H ≃+* H) σ
      (New.BrumerStark.divAct (G := H ≃+* H) σ⁻¹ d.1)
      (New.BrumerStark.primeAct (G := H ≃+* H) σ
        (New.BrumerStark.primeAct (G := H ≃+* H) σ⁻¹ w)) = d.1 w
    rw [New.BrumerStark.divAct_apply, New.BrumerStark.divAct_apply]
  exact
    { toFun := QuotientAddGroup.map (New.BrumerStark.principalDivisors H S')
        (New.BrumerStark.principalDivisors H S') f
        (fun d hd ↦ divAct_mem_principalDivisors_of_stable σ hS' hd)
      invFun := QuotientAddGroup.map (New.BrumerStark.principalDivisors H S')
        (New.BrumerStark.principalDivisors H S') g
        (fun d hd ↦ divAct_symm_mem_principalDivisors_of_stable σ hS' hd)
      left_inv := fun q ↦ by
        obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        change QuotientAddGroup.mk (g (f d)) = QuotientAddGroup.mk d
        rw [hgf]
      right_inv := fun q ↦ by
        obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        change QuotientAddGroup.mk (f (g d)) = QuotientAddGroup.mk d
        rw [hfg]
      map_add' := fun _ _ ↦ map_add _ _ _ }

lemma brumerStarkRayClassAut_mk (σ : H ≃+* H) {S' : Set (FinPlace H)}
    (hS' : ∀ w : FinPlace H, w ∈ S' ↔ w.comap σ.toRingHom ∈ S')
    (d : New.BrumerStark.divisorsOff H S') :
    brumerStarkRayClassAut σ hS' (QuotientAddGroup.mk d) =
      QuotientAddGroup.mk
        (⟨New.BrumerStark.divAct (G := H ≃+* H) σ d.1,
          divAct_mem_divisorsOff_of_stable σ hS' d.2⟩ : New.BrumerStark.divisorsOff H S') := rfl

end BrumerStarkBridge

/-! ## Section 3: Galois action of `(g : Gal(Ω/E), ε : Bool)` on `H_b` and Artin equivariance -/

section GaloisAction

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω]

/-- The ring automorphism of `Ω` given by `z ↦ g • z` (`ε = false`) or `z ↦ cmConj (g • z)`
(`ε = true`). -/
def twistAutΩ (g : Gal(New.Ω / E)) (ε : Bool) : New.Ω ≃+* New.Ω :=
  bif ε then (MulSemiringAction.toRingAut Gal(New.Ω / E) New.Ω g).trans New.cmConj
  else MulSemiringAction.toRingAut Gal(New.Ω / E) New.Ω g

omit [NumberField E] [IsCMField E] in
lemma twistAutΩ_apply_false (g : Gal(New.Ω / E)) (z : New.Ω) :
    twistAutΩ g false z = g • z := rfl

omit [NumberField E] [IsCMField E] in
lemma twistAutΩ_apply_true (g : Gal(New.Ω / E)) (z : New.Ω) :
    twistAutΩ g true z = New.cmConj (g • z) := rfl

lemma twistAutΩ_smul (g : Gal(New.Ω / E)) (ε : Bool) (x : Gal(New.Ω / E)) (z : New.Ω) :
    twistAutΩ g ε (x • z) = twistConj g ε x • twistAutΩ g ε z := by
  cases ε
  · change g • (x • z) = (g * x * g⁻¹) • (g • z)
    rw [mul_smul, mul_smul, inv_smul_smul]
  · change New.cmConj (g • (x • z)) = New.conjGal (g * x * g⁻¹) • New.cmConj (g • z)
    have h1 : g • (x • z) = (g * x * g⁻¹) • (g • z) := by
      rw [mul_smul, mul_smul, inv_smul_smul]
    rw [h1]
    have h2 : New.cmConj (New.conjGal (g * x * g⁻¹) • New.cmConj (g • z)) =
        (g * x * g⁻¹) • New.cmConj (New.cmConj (g • z)) :=
      New.cmConj_conjGal_smul (E := E) (g * x * g⁻¹) (New.cmConj (g • z))
    rw [New.cmConj_cmConj] at h2
    have h4 := congrArg New.cmConj h2
    simpa [New.cmConj_cmConj] using h4.symm

lemma twistConj_mem_layerKer' {b : ℕ} {x : Gal(New.Ω / E)} (hx : x ∈ New.OddPart.layerKer ℓ E b)
    (g : Gal(New.Ω / E)) (ε : Bool) :
    twistConj g ε x ∈ New.OddPart.layerKer ℓ E b := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  have hgx : g * x * g⁻¹ ∈ New.OddPart.layerKer ℓ E b := by
    change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (g * x * g⁻¹) = 1
    have hx' : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) x = 1 := hx
    simp [map_mul, map_inv, hx']
  cases ε
  · exact hgx
  · change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)
      (New.conjGal (g * x * g⁻¹)) = 1
    have hgx' : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (g * x * g⁻¹) = 1 := hgx
    rw [New.cyclotomicCharMod_prime_pow_eq] at hgx' ⊢
    simpa using hgx'

lemma twistAutΩ_mem_layerField {b : ℕ} (g : Gal(New.Ω / E)) (ε : Bool) {z : New.Ω}
    (hz : z ∈ layerField ℓ E b) : twistAutΩ g ε z ∈ layerField ℓ E b := by
  intro ⟨y, hy⟩
  change y • twistAutΩ g ε z = twistAutΩ g ε z
  have hy_pre : ∃ x ∈ New.OddPart.layerKer ℓ E b, twistConj g ε x = y := by
    cases ε
    · refine ⟨g⁻¹ * y * g, ?_, by change g * (g⁻¹ * y * g) * g⁻¹ = y; group⟩
      simpa [twistConj] using twistConj_mem_layerKer' (ℓ := ℓ) (b := b) hy g⁻¹ false
    · have hcy : New.conjGal y ∈ New.OddPart.layerKer ℓ E b := by
        simpa [twistConj] using twistConj_mem_layerKer' (ℓ := ℓ) (b := b) hy 1 true
      refine ⟨g⁻¹ * New.conjGal y * g, ?_, ?_⟩
      · simpa [twistConj] using twistConj_mem_layerKer' (ℓ := ℓ) (b := b) hcy g⁻¹ false
      · change New.conjGal (g * (g⁻¹ * New.conjGal y * g) * g⁻¹) = y
        have h1 : g * (g⁻¹ * New.conjGal y * g) * g⁻¹ = New.conjGal y := by group
        rw [h1, New.conjGal_conjGal]
  obtain ⟨x, hx, rfl⟩ := hy_pre
  rw [← twistAutΩ_smul]
  have hxz : x • z = z := hz ⟨x, hx⟩
  rw [hxz]

lemma twistAutΩ_symm_mem_layerField {b : ℕ} (g : Gal(New.Ω / E)) (ε : Bool) {z : New.Ω}
    (hz : z ∈ layerField ℓ E b) : (twistAutΩ g ε).symm z ∈ layerField ℓ E b := by
  intro ⟨x, hx⟩
  change x • (twistAutΩ g ε).symm z = (twistAutΩ g ε).symm z
  apply (twistAutΩ g ε).injective
  rw [twistAutΩ_smul, RingEquiv.apply_symm_apply]
  exact hz ⟨twistConj g ε x, twistConj_mem_layerKer' hx g ε⟩

/-- The ring automorphism of `H_b = layerField ℓ E b` induced by `(g : Gal(Ω/E), ε : Bool)`. -/
def twistAutLayerField (b : ℕ) (g : Gal(New.Ω / E)) (ε : Bool) :
    layerField ℓ E b ≃+* layerField ℓ E b where
  toFun z := ⟨twistAutΩ g ε z.1, twistAutΩ_mem_layerField g ε z.2⟩
  invFun z := ⟨(twistAutΩ g ε).symm z.1, twistAutΩ_symm_mem_layerField g ε z.2⟩
  left_inv z := Subtype.ext ((twistAutΩ g ε).symm_apply_apply z.1)
  right_inv z := Subtype.ext ((twistAutΩ g ε).apply_symm_apply z.1)
  map_mul' x y := Subtype.ext (map_mul (twistAutΩ g ε) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (twistAutΩ g ε) x.1 y.1)

lemma twistAutLayerField_val {b : ℕ} (g : Gal(New.Ω / E)) (ε : Bool) (z : layerField ℓ E b) :
    ((twistAutLayerField b g ε z : layerField ℓ E b) : New.Ω) = twistAutΩ g ε z.1 := rfl

lemma twistAutLayerField_symm_val {b : ℕ} (g : Gal(New.Ω / E)) (ε : Bool) (z : layerField ℓ E b) :
    (((twistAutLayerField b g ε).symm z : layerField ℓ E b) : New.Ω) =
      (twistAutΩ g ε).symm z.1 := rfl

lemma twistAutLayerField_fixes_maxReal {b : ℕ} (g : Gal(New.Ω / E)) (ε : Bool)
    (x : maximalRealSubfield E) :
    twistAutLayerField b g ε (algebraMap E (layerField ℓ E b) (algebraMap (maximalRealSubfield E) E x)) =
      algebraMap E (layerField ℓ E b) (algebraMap (maximalRealSubfield E) E x) := by
  apply Subtype.ext
  rw [twistAutLayerField_val]
  have hgx : g • algebraMap E New.Ω (x : E) = algebraMap E New.Ω (x : E) :=
    smul_algebraMap g (x : E)
  cases ε
  · exact hgx
  · change New.cmConj (g • algebraMap E New.Ω (x : E)) = algebraMap E New.Ω (x : E)
    rw [hgx]
    have hcm : New.cmConj (algebraMap E New.Ω (x : E)) = algebraMap E New.Ω (star (x : E)) :=
      New.cmConj_algebraMap (x : E)
    have hst : star (x : E) = (x : E) := New.mem_maximalRealSubfield_iff_star_eq.1 x.2
    rw [hcm, hst]

private lemma adeleMap_comp_ringHom {K : Type*} [Field K] [NumberField K] (f₁ f₂ : K →+* K) :
    (New.adeleMap f₂).comp (New.adeleMap f₁) = New.adeleMap (f₂.comp f₁) := by
  apply RingHom.ext
  exact New.denseRange_algebraMap_finAdele.eq (fun x ↦ by simp)
    ((New.continuous_adeleMap f₂).comp (New.continuous_adeleMap f₁))
    (New.continuous_adeleMap (f₂.comp f₁))

private lemma adeleMap_id_ringHom {K : Type*} [Field K] [NumberField K] :
    New.adeleMap (RingHom.id K) = RingHom.id (𝔸f K) := by
  apply RingHom.ext
  exact New.denseRange_algebraMap_finAdele.eq (fun x ↦ by simp) (New.continuous_adeleMap _) continuous_id

/-- The finite-idele automorphism of `H_b` induced by `twistAutLayerField b g ε`. -/
def twistIdeleAut (b : ℕ) (g : Gal(New.Ω / E)) (ε : Bool) :
    (𝔸f (layerField ℓ E b))ˣ ≃* (𝔸f (layerField ℓ E b))ˣ where
  toFun := Units.map (New.adeleMap (twistAutLayerField b g ε).toRingHom).toMonoidHom
  invFun := Units.map (New.adeleMap (twistAutLayerField b g ε).symm.toRingHom).toMonoidHom
  left_inv a := by
    apply Units.ext
    change New.adeleMap (twistAutLayerField b g ε).symm.toRingHom
      (New.adeleMap (twistAutLayerField b g ε).toRingHom a.val) = a.val
    have hcomp := RingHom.congr_fun
      (adeleMap_comp_ringHom (twistAutLayerField b g ε).toRingHom
        (twistAutLayerField b g ε).symm.toRingHom) a.val
    have hid : (twistAutLayerField b g ε).symm.toRingHom.comp
        (twistAutLayerField b g ε).toRingHom = RingHom.id _ := by
      apply RingHom.ext
      intro z
      exact (twistAutLayerField b g ε).symm_apply_apply z
    rw [RingHom.comp_apply] at hcomp
    rw [hcomp, hid, adeleMap_id_ringHom]
    rfl
  right_inv a := by
    apply Units.ext
    change New.adeleMap (twistAutLayerField b g ε).toRingHom
      (New.adeleMap (twistAutLayerField b g ε).symm.toRingHom a.val) = a.val
    have hcomp := RingHom.congr_fun
      (adeleMap_comp_ringHom (twistAutLayerField b g ε).symm.toRingHom
        (twistAutLayerField b g ε).toRingHom) a.val
    have hid : (twistAutLayerField b g ε).toRingHom.comp
        (twistAutLayerField b g ε).symm.toRingHom = RingHom.id _ := by
      apply RingHom.ext
      intro z
      exact (twistAutLayerField b g ε).apply_symm_apply z
    rw [RingHom.comp_apply] at hcomp
    rw [hcomp, hid, adeleMap_id_ringHom]
    rfl
  map_mul' a₁ a₂ := map_mul _ a₁ a₂

lemma twistIdeleAut_principalIdele {b : ℕ} (g : Gal(New.Ω / E)) (ε : Bool)
    (x : (layerField ℓ E b)ˣ) :
    twistIdeleAut b g ε (New.principalIdele x) =
      New.principalIdele (Units.map (twistAutLayerField b g ε).toMonoidHom x) := by
  apply Units.ext
  exact New.adeleMap_algebraMap (twistAutLayerField b g ε).toRingHom x.val

/-- **Artin equivariance on `layerField ℓ E b`:** for every `(g : Gal(Ω/E), ε : Bool)`, if the
Artin symbol of `a : (𝔸f H_b)ˣ` is `x : layerKer ℓ E b`, then the Artin symbol of
`twistIdeleAut b g ε a` is `twistConj g ε x`. -/
theorem artinMap_twistIdeleAut {b : ℕ} (g : Gal(New.Ω / E)) (ε : Bool)
    {a : (𝔸f (layerField ℓ E b))ˣ} {x : New.OddPart.layerKer ℓ E b}
    (ha : New.artinMap (New.OddPart.layerKer ℓ E b) a = x) :
    New.artinMap (New.OddPart.layerKer ℓ E b) (twistIdeleAut b g ε a) =
      (⟨twistConj g ε x.1, twistConj_mem_layerKer' x.2 g ε⟩ : New.OddPart.layerKer ℓ E b) := by
  let H := layerField ℓ E b
  let σ : H ≃+* H := twistAutLayerField b g ε
  let _ : Algebra H H := σ.symm.toRingHom.toAlgebra
  have h_incl : (a : 𝔸f H) = New.finAdeleIncl H H (twistIdeleAut b g ε a : 𝔸f H) := by
    change a.val = New.adeleMap σ.symm.toRingHom (New.adeleMap σ.toRingHom a.val)
    have := (twistIdeleAut b g ε).symm_apply_apply a
    exact (congrArg Units.val this).symm
  have h_norm : a.map (New.adeleNorm H H) = twistIdeleAut b g ε a := by
    apply Units.ext
    change New.adeleNorm H H a.val = (twistIdeleAut b g ε a).val
    rw [h_incl, New.adeleNorm_finAdeleIncl,
      Module.finrank_of_bijective_algebraMap σ.symm.bijective, pow_one]
  rw [← h_norm]
  refine New.artinMap_map_adeleNorm (Γ := New.OddPart.layerKer ℓ E b)
    (Γ' := New.OddPart.layerKer ℓ E b) ha (twistAutΩ g ε).symm.toRingHom ?_ ?_
  · intro z
    exact (twistAutLayerField_symm_val g ε z).symm
  · intro z
    apply (twistAutΩ g ε).injective
    change twistAutΩ g ε ((twistAutΩ g ε).symm (twistConj g ε x.1 • z)) =
      twistAutΩ g ε (x.1 • (twistAutΩ g ε).symm z)
    rw [RingEquiv.apply_symm_apply, twistAutΩ_smul, RingEquiv.apply_symm_apply]

lemma twistIdeleAut_mem_rayIdeleSubgroup {b : ℕ} (g : Gal(New.Ω / E)) (ε : Bool)
    {S T : Set (FinPlace (layerField ℓ E b))}
    (hS : ∀ w : FinPlace (layerField ℓ E b),
      w ∈ S ↔ w.comap (twistAutLayerField b g ε).toRingHom ∈ S)
    (hT : ∀ w : FinPlace (layerField ℓ E b),
      w ∈ T ↔ w.comap (twistAutLayerField b g ε).toRingHom ∈ T)
    {a : (𝔸f (layerField ℓ E b))ˣ} (ha : a ∈ New.rayIdeleSubgroup (layerField ℓ E b) S T) :
    twistIdeleAut b g ε a ∈ New.rayIdeleSubgroup (layerField ℓ E b) S T := by
  let σ := (twistAutLayerField b g ε).toRingHom
  have hsurj : Function.Surjective σ := (twistAutLayerField b g ε).surjective
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have h_at : (twistIdeleAut b g ε a).val w = New.locMap σ rfl (a.val (w.comap σ)) :=
      New.adeleMap_apply σ rfl a.val
    rw [h_at, ← map_one (New.locMap σ rfl), ← map_sub,
      New.v_locMap_eq_of_surjective σ rfl hsurj]
    exact ha.1 _ ((hT w).1 hw)
  · have h_at : (twistIdeleAut b g ε a).val w = New.locMap σ rfl (a.val (w.comap σ)) :=
      New.adeleMap_apply σ rfl a.val
    rw [h_at, New.v_locMap_eq_of_surjective σ rfl hsurj]
    refine ha.2 _ ?_
    rintro (h | h)
    · exact hw (Or.inl ((hS w).2 h))
    · exact hw (Or.inr ((hT w).2 h))

lemma twistIdeleAut_mem_sup_iff {b : ℕ} (g : Gal(New.Ω / E)) (ε : Bool)
    {S T : Set (FinPlace (layerField ℓ E b))}
    (hS : ∀ w : FinPlace (layerField ℓ E b),
      w ∈ S ↔ w.comap (twistAutLayerField b g ε).toRingHom ∈ S)
    (hT : ∀ w : FinPlace (layerField ℓ E b),
      w ∈ T ↔ w.comap (twistAutLayerField b g ε).toRingHom ∈ T)
    (a : (𝔸f (layerField ℓ E b))ˣ) :
    twistIdeleAut b g ε a ∈ New.principalIdele.range ⊔ New.rayIdeleSubgroup (layerField ℓ E b) S T ↔
      a ∈ New.principalIdele.range ⊔ New.rayIdeleSubgroup (layerField ℓ E b) S T := by
  let Hsub := New.principalIdele.range ⊔ New.rayIdeleSubgroup (layerField ℓ E b) S T
  have hfwd : ∀ a' ∈ Hsub, twistIdeleAut b g ε a' ∈ Hsub := by
    intro a' ha'
    obtain ⟨_, ⟨x, rfl⟩, u, hu, rfl⟩ := Subgroup.mem_sup.1 ha'
    rw [map_mul, twistIdeleAut_principalIdele]
    exact Subgroup.mem_sup.2 ⟨_, ⟨_, rfl⟩, twistIdeleAut b g ε u,
      twistIdeleAut_mem_rayIdeleSubgroup g ε hS hT hu, rfl⟩
  refine ⟨fun h ↦ ?_, hfwd a⟩
  obtain ⟨_, ⟨x, rfl⟩, u, hu, hxu⟩ := Subgroup.mem_sup.1 h
  have ha_eq : a = (twistIdeleAut b g ε).symm (New.principalIdele x * u) := by
    rw [hxu, (twistIdeleAut b g ε).symm_apply_apply]
  rw [ha_eq, map_mul]
  refine Subgroup.mem_sup.2 ⟨(twistIdeleAut b g ε).symm (New.principalIdele x), ?_,
    (twistIdeleAut b g ε).symm u, ?_, rfl⟩
  · refine ⟨Units.map (twistAutLayerField b g ε).symm.toMonoidHom x, ?_⟩
    apply Units.ext
    exact (New.adeleMap_algebraMap (twistAutLayerField b g ε).symm.toRingHom x.val).symm
  · let σi := (twistAutLayerField b g ε).symm.toRingHom
    have hsurj : Function.Surjective σi := (twistAutLayerField b g ε).symm.surjective
    have hcomap_cancel (w : FinPlace (layerField ℓ E b)) :
        (w.comap σi).comap (twistAutLayerField b g ε).toRingHom = w := by
      apply HeightOneSpectrum.ext
      ext y
      rw [FinPlace.mem_comap, FinPlace.mem_comap]
      have hy : (NumberField.RingOfIntegers.mapRingHom σi
          (NumberField.RingOfIntegers.mapRingHom (twistAutLayerField b g ε).toRingHom y)) = y := by
        apply Subtype.ext
        exact (twistAutLayerField b g ε).symm_apply_apply y.1
      exact Iff.of_eq (congrArg (· ∈ w.asIdeal) hy)
    have hS' (w : FinPlace (layerField ℓ E b)) : w ∈ S ↔ w.comap σi ∈ S := by
      have := hS (w.comap σi)
      rw [hcomap_cancel w] at this
      exact this.symm
    have hT' (w : FinPlace (layerField ℓ E b)) : w ∈ T ↔ w.comap σi ∈ T := by
      have := hT (w.comap σi)
      rw [hcomap_cancel w] at this
      exact this.symm
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have h_at : ((twistIdeleAut b g ε).symm u).val w = New.locMap σi rfl (u.val (w.comap σi)) :=
        New.adeleMap_apply σi rfl u.val
      rw [h_at, ← map_one (New.locMap σi rfl), ← map_sub,
        New.v_locMap_eq_of_surjective σi rfl hsurj]
      exact hu.1 _ ((hT' w).1 hw)
    · have h_at : ((twistIdeleAut b g ε).symm u).val w = New.locMap σi rfl (u.val (w.comap σi)) :=
        New.adeleMap_apply σi rfl u.val
      rw [h_at, New.v_locMap_eq_of_surjective σi rfl hsurj]
      refine hu.2 _ ?_
      rintro (h | h)
      · exact hw (Or.inl ((hS' w).2 h))
      · exact hw (Or.inr ((hT' w).2 h))

/-- The Galois automorphism of `IdeleRayClassGroup (layerField ℓ E b) S T` induced by `(g, ε)`. -/
def twistRayClassAut (b : ℕ) (g : Gal(New.Ω / E)) (ε : Bool)
    {S T : Set (FinPlace (layerField ℓ E b))}
    (hS : ∀ w, w ∈ S ↔ w.comap (twistAutLayerField b g ε).toRingHom ∈ S)
    (hT : ∀ w, w ∈ T ↔ w.comap (twistAutLayerField b g ε).toRingHom ∈ T) :
    New.IdeleRayClassGroup (layerField ℓ E b) S T ≃*
      New.IdeleRayClassGroup (layerField ℓ E b) S T where
  toFun := QuotientGroup.map
    (New.principalIdele.range ⊔ New.rayIdeleSubgroup (layerField ℓ E b) S T)
    (New.principalIdele.range ⊔ New.rayIdeleSubgroup (layerField ℓ E b) S T)
    (twistIdeleAut b g ε).toMonoidHom
    (fun a ha ↦ (twistIdeleAut_mem_sup_iff g ε hS hT a).2 ha)
  invFun := QuotientGroup.map
    (New.principalIdele.range ⊔ New.rayIdeleSubgroup (layerField ℓ E b) S T)
    (New.principalIdele.range ⊔ New.rayIdeleSubgroup (layerField ℓ E b) S T)
    (twistIdeleAut b g ε).symm.toMonoidHom
    (fun a ha ↦ by
      change (twistIdeleAut b g ε).symm a ∈
        New.principalIdele.range ⊔ New.rayIdeleSubgroup (layerField ℓ E b) S T
      rw [← twistIdeleAut_mem_sup_iff g ε hS hT]
      simpa using ha)
  left_inv q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk ((twistIdeleAut b g ε).symm (twistIdeleAut b g ε a)) = QuotientGroup.mk a
    simp
  right_inv q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (twistIdeleAut b g ε ((twistIdeleAut b g ε).symm a)) = QuotientGroup.mk a
    simp
  map_mul' _ _ := map_mul _ _ _

lemma twistRayClassAut_mk {b : ℕ} (g : Gal(New.Ω / E)) (ε : Bool)
    {S T : Set (FinPlace (layerField ℓ E b))}
    (hS : ∀ w, w ∈ S ↔ w.comap (twistAutLayerField b g ε).toRingHom ∈ S)
    (hT : ∀ w, w ∈ T ↔ w.comap (twistAutLayerField b g ε).toRingHom ∈ T)
    (a : (𝔸f (layerField ℓ E b))ˣ) :
    twistRayClassAut b g ε hS hT (QuotientGroup.mk a) =
      QuotientGroup.mk (twistIdeleAut b g ε a) := rfl

lemma empty_stable_twist (b : ℕ) (g : Gal(New.Ω / E)) (ε : Bool) :
    ∀ w : FinPlace (layerField ℓ E b),
      w ∈ (∅ : Set (FinPlace (layerField ℓ E b))) ↔
        w.comap (twistAutLayerField b g ε).toRingHom ∈ (∅ : Set (FinPlace (layerField ℓ E b))) :=
  fun _ ↦ Iff.rfl

lemma placesDividing_stable_twist (b : ℕ) (g : Gal(New.Ω / E)) (ε : Bool) :
    ∀ w : FinPlace (layerField ℓ E b),
      w ∈ New.placesDividing (layerField ℓ E b) ℓ ↔
        w.comap (twistAutLayerField b g ε).toRingHom ∈ New.placesDividing (layerField ℓ E b) ℓ := by
  intro w
  change (ℓ : 𝓞 (layerField ℓ E b)) ∈ w.asIdeal ↔
    (ℓ : 𝓞 (layerField ℓ E b)) ∈ (w.comap (twistAutLayerField b g ε).toRingHom).asIdeal
  rw [FinPlace.mem_comap]
  have hnat : NumberField.RingOfIntegers.mapRingHom (twistAutLayerField b g ε).toRingHom
      (ℓ : 𝓞 (layerField ℓ E b)) = (ℓ : 𝓞 (layerField ℓ E b)) := map_natCast _ ℓ
  rw [hnat]

lemma layerPlacesAbove_stable_twist (b : ℕ) (g : Gal(New.Ω / E)) (ε : Bool)
    (𝔮 : FinPlace (maximalRealSubfield E)) :
    ∀ w : FinPlace (layerField ℓ E b),
      w ∈ layerPlacesAbove ℓ E b 𝔮 ↔
        w.comap (twistAutLayerField b g ε).toRingHom ∈ layerPlacesAbove ℓ E b 𝔮 := by
  intro w
  have hbelow : ((w.comap (twistAutLayerField b g ε).toRingHom).below E).below
      (maximalRealSubfield E) = (w.below E).below (maximalRealSubfield E) := by
    apply HeightOneSpectrum.ext
    ext x
    change _ ∈ (w.comap (twistAutLayerField b g ε).toRingHom).asIdeal ↔ _ ∈ w.asIdeal
    rw [FinPlace.mem_comap]
    have hfix' : NumberField.RingOfIntegers.mapRingHom (twistAutLayerField b g ε).toRingHom
        (algebraMap (𝓞 E) (𝓞 (layerField ℓ E b))
          (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) x)) =
        algebraMap (𝓞 E) (𝓞 (layerField ℓ E b))
          (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) x) := by
      apply Subtype.ext
      exact twistAutLayerField_fixes_maxReal (ℓ := ℓ) (b := b) g ε (x : maximalRealSubfield E)
    rw [hfix']
  simp only [layerPlacesAbove, Set.mem_ofPred_eq, hbelow]

/-- Complex conjugation `c` acting on `IdeleRayClassGroup (layerField ℓ E b) S T`. -/
abbrev starRayClassAut (b : ℕ) {S T : Set (FinPlace (layerField ℓ E b))}
    (hS : ∀ w, w ∈ S ↔ w.comap (twistAutLayerField b 1 true).toRingHom ∈ S)
    (hT : ∀ w, w ∈ T ↔ w.comap (twistAutLayerField b 1 true).toRingHom ∈ T) :
    New.IdeleRayClassGroup (layerField ℓ E b) S T ≃*
      New.IdeleRayClassGroup (layerField ℓ E b) S T :=
  twistRayClassAut b 1 true hS hT

/-- Action of `g ∈ Gal(Ω/E)` on `IdeleRayClassGroup (layerField ℓ E b) S T`. -/
abbrev galRayClassAut (b : ℕ) (g : Gal(New.Ω / E)) {S T : Set (FinPlace (layerField ℓ E b))}
    (hS : ∀ w, w ∈ S ↔ w.comap (twistAutLayerField b g false).toRingHom ∈ S)
    (hT : ∀ w, w ∈ T ↔ w.comap (twistAutLayerField b g false).toRingHom ∈ T) :
    New.IdeleRayClassGroup (layerField ℓ E b) S T ≃*
      New.IdeleRayClassGroup (layerField ℓ E b) S T :=
  twistRayClassAut b g false hS hT

/-- The minus-part submodule of `Additive (IdeleRayClassGroup (layerField ℓ E b) S T) →+ M`:
homomorphisms `ψ` satisfying `ψ (c • x) = -ψ x`. -/
def rayClassDualMinus (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] (O : Type) [CommRing O] (b B : ℕ)
    (S T : Set (FinPlace (layerField ℓ E b)))
    (hS : ∀ w, w ∈ S ↔ w.comap (twistAutLayerField b 1 true).toRingHom ∈ S)
    (hT : ∀ w, w ∈ T ↔ w.comap (twistAutLayerField b 1 true).toRingHom ∈ T) :
    Submodule O
      (Additive (New.IdeleRayClassGroup (layerField ℓ E b) S T) →+
        (Unit → New.QuotSpan ((ℓ : O) ^ B))) where
  carrier := {ψ | ∀ x, ψ ((starRayClassAut b hS hT).toAdditive x) = -ψ x}
  add_mem' {ψ₁ ψ₂} h₁ h₂ x := by
    simp only [AddMonoidHom.add_apply, h₁ x, h₂ x, neg_add]
  zero_mem' x := by simp
  smul_mem' c ψ h x := by
    simp only [AddMonoidHom.smul_apply, h x, smul_neg]

end GaloisAction

/-! ## Section 4: Unified Layer Duality, Node D1, Node D2, and Node D2-ray -/

section LayerDuality

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω] {O : Type} [CommRing O]

omit [NumberField E] [IsCMField E] in
private lemma mem_inertiaGroup_layerKer_iff {b : ℕ} (A : New.ClosurePlace)
    (x : New.OddPart.layerKer ℓ E b) :
    x ∈ New.inertiaGroup (New.OddPart.layerKer ℓ E b) A ↔
      (x : Gal(New.Ω / E)) ∈ New.inertiaGroup Gal(New.Ω / E) A := Iff.rfl

omit [NumberField E] [IsCMField E] in
private lemma mem_decompGroup_layerKer_iff {b : ℕ} (A : New.ClosurePlace)
    (x : New.OddPart.layerKer ℓ E b) :
    x ∈ New.decompGroup (New.OddPart.layerKer ℓ E b) A ↔
      (x : Gal(New.Ω / E)) ∈ New.decompGroup Gal(New.Ω / E) A := Iff.rfl

/-- General identification of `layerChars` with `rayClassChars` once the vanishing set `I`
matches `(S, T)` on `layerKer ℓ E b`. -/
def layerCharsEquivRayClassChars {b B : ℕ} {I : Set Gal(New.Ω / E)}
    {S T : Set (FinPlace (layerField ℓ E b))}
    (hI_iff : ∀ x : New.OddPart.layerKer ℓ E b, (x : Gal(New.Ω / E)) ∈ I ↔
      (∃ w ∉ T, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.inertiaGroup (New.OddPart.layerKer ℓ E b) A) ∨
      (∃ w ∈ S, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.decompGroup (New.OddPart.layerKer ℓ E b) A)) :
    New.OddPart.layerChars ℓ E O b B I ≃ₗ[O]
      New.rayClassChars (New.OddPart.layerKer ℓ E b) (layerField ℓ E b) O
        (Unit → New.QuotSpan ((ℓ : O) ^ B)) S T where
  toFun φ := ⟨φ.1, φ.2.1, φ.2.2.1,
    fun w hw A hA g hg ↦ φ.2.2.2 g ((hI_iff g).2 (Or.inl ⟨w, hw, A, hA, hg⟩)),
    fun w hw A hA g hg ↦ φ.2.2.2 g ((hI_iff g).2 (Or.inr ⟨w, hw, A, hA, hg⟩))⟩
  invFun φ := ⟨φ.1, φ.2.1, φ.2.2.1, fun x hx ↦ by
    rcases (hI_iff x).1 hx with ⟨w, hw, A, hA, hgx⟩ | ⟨w, hw, A, hA, hgx⟩
    · exact φ.2.2.2.1 w hw A hA x hgx
    · exact φ.2.2.2.2 w hw A hA x hgx⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Master Layer-Class Duality Equivalence** on `layerChars` for any vanishing set `I` matching
`(S, T)` on `H_b = layerField ℓ E b`. -/
def layerCharsDualEquiv {b B : ℕ} {I : Set Gal(New.Ω / E)}
    {S T : Set (FinPlace (layerField ℓ E b))}
    (hI_iff : ∀ x : New.OddPart.layerKer ℓ E b, (x : Gal(New.Ω / E)) ∈ I ↔
      (∃ w ∉ T, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.inertiaGroup (New.OddPart.layerKer ℓ E b) A) ∨
      (∃ w ∈ S, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.decompGroup (New.OddPart.layerKer ℓ E b) A))
    (hT : T.Finite) (hST : Disjoint S T)
    (hTℓ : ∀ w ∈ T, (ℓ : 𝓞 (layerField ℓ E b)) ∉ w.asIdeal) :
    New.OddPart.layerChars ℓ E O b B I ≃ₗ[O]
      (Additive (New.IdeleRayClassGroup (layerField ℓ E b) S T) →+
        (Unit → New.QuotSpan ((ℓ : O) ^ B))) :=
  (layerCharsEquivRayClassChars hI_iff).trans
    (New.cftRayClassDualEquiv O (Unit → New.QuotSpan ((ℓ : O) ^ B))
      (quotSpan_pow_nsmul_eq_zero ℓ B) S T hT hST hTℓ)

theorem layerCharsDualEquiv_apply {b B : ℕ} {I : Set Gal(New.Ω / E)}
    {S T : Set (FinPlace (layerField ℓ E b))}
    (hI_iff : ∀ x : New.OddPart.layerKer ℓ E b, (x : Gal(New.Ω / E)) ∈ I ↔
      (∃ w ∉ T, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.inertiaGroup (New.OddPart.layerKer ℓ E b) A) ∨
      (∃ w ∈ S, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.decompGroup (New.OddPart.layerKer ℓ E b) A))
    (hT : T.Finite) (hST : Disjoint S T)
    (hTℓ : ∀ w ∈ T, (ℓ : 𝓞 (layerField ℓ E b)) ∉ w.asIdeal)
    (φ : New.OddPart.layerChars ℓ E O b B I) (a : (𝔸f (layerField ℓ E b))ˣ)
    (x : New.OddPart.layerKer ℓ E b) (hx : New.artinMap (New.OddPart.layerKer ℓ E b) a = x) :
    layerCharsDualEquiv hI_iff hT hST hTℓ φ (Additive.ofMul (QuotientGroup.mk a)) = φ.1 x :=
  New.cftRayClassDualEquiv_apply (quotSpan_pow_nsmul_eq_zero ℓ B) hT hST hTℓ
    (layerCharsEquivRayClassChars hI_iff φ) a x hx

/-- `layerCharsDualEquiv` intertwines `layerCharsConj g` with precomposition by `galRayClassAut b g⁻¹`. -/
theorem layerCharsDualEquiv_conj {b B : ℕ} {I : Set Gal(New.Ω / E)}
    {S T : Set (FinPlace (layerField ℓ E b))}
    (hI_iff : ∀ x : New.OddPart.layerKer ℓ E b, (x : Gal(New.Ω / E)) ∈ I ↔
      (∃ w ∉ T, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.inertiaGroup (New.OddPart.layerKer ℓ E b) A) ∨
      (∃ w ∈ S, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.decompGroup (New.OddPart.layerKer ℓ E b) A))
    (hT : T.Finite) (hST : Disjoint S T)
    (hTℓ : ∀ w ∈ T, (ℓ : 𝓞 (layerField ℓ E b)) ∉ w.asIdeal)
    (g : Gal(New.Ω / E)) (hgI : ∀ x ∈ I, g⁻¹ * x * g ∈ I)
    (hS : ∀ w, w ∈ S ↔ w.comap (twistAutLayerField b g⁻¹ false).toRingHom ∈ S)
    (hT_st : ∀ w, w ∈ T ↔ w.comap (twistAutLayerField b g⁻¹ false).toRingHom ∈ T)
    (φ : New.OddPart.layerChars ℓ E O b B I)
    (c : Additive (New.IdeleRayClassGroup (layerField ℓ E b) S T)) :
    layerCharsDualEquiv hI_iff hT hST hTℓ (New.OddPart.layerCharsConj g hgI φ) c =
      layerCharsDualEquiv hI_iff hT hST hTℓ φ
        ((galRayClassAut b g⁻¹ hS hT_st).toAdditive c) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective c.toMul
  have hc : c = Additive.ofMul (QuotientGroup.mk a) := ha.symm
  rw [hc]
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (New.artinMap (New.OddPart.layerKer ℓ E b) a)
  have h1 := layerCharsDualEquiv_apply hI_iff hT hST hTℓ
    (New.OddPart.layerCharsConj g hgI φ) a x hx.symm
  have hart := artinMap_twistIdeleAut (ℓ := ℓ) (b := b) g⁻¹ false hx.symm
  have h2 := layerCharsDualEquiv_apply hI_iff hT hST hTℓ φ (twistIdeleAut b g⁻¹ false a)
    ⟨twistConj g⁻¹ false x.1, twistConj_mem_layerKer' x.2 g⁻¹ false⟩ hart
  rw [h1]
  change _ = layerCharsDualEquiv hI_iff hT hST hTℓ φ
    (Additive.ofMul (QuotientGroup.mk (twistIdeleAut b g⁻¹ false a)))
  rw [h2]
  refine congrArg φ.1 (Subtype.ext ?_)
  change g⁻¹ * (x : Gal(New.Ω / E)) * g = g⁻¹ * (x : Gal(New.Ω / E)) * (g⁻¹)⁻¹
  rw [inv_inv]

/-- `layerCharsDualEquiv` intertwines `layerCharsStar` with precomposition by `starRayClassAut`. -/
theorem layerCharsDualEquiv_star {b B : ℕ} {I : Set Gal(New.Ω / E)}
    {S T : Set (FinPlace (layerField ℓ E b))}
    (hI_iff : ∀ x : New.OddPart.layerKer ℓ E b, (x : Gal(New.Ω / E)) ∈ I ↔
      (∃ w ∉ T, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.inertiaGroup (New.OddPart.layerKer ℓ E b) A) ∨
      (∃ w ∈ S, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.decompGroup (New.OddPart.layerKer ℓ E b) A))
    (hT : T.Finite) (hST : Disjoint S T)
    (hTℓ : ∀ w ∈ T, (ℓ : 𝓞 (layerField ℓ E b)) ∉ w.asIdeal)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I)
    (hS : ∀ w, w ∈ S ↔ w.comap (twistAutLayerField b 1 true).toRingHom ∈ S)
    (hT_st : ∀ w, w ∈ T ↔ w.comap (twistAutLayerField b 1 true).toRingHom ∈ T)
    (φ : New.OddPart.layerChars ℓ E O b B I)
    (c : Additive (New.IdeleRayClassGroup (layerField ℓ E b) S T)) :
    layerCharsDualEquiv hI_iff hT hST hTℓ (New.OddPart.layerCharsStar hI_star φ) c =
      layerCharsDualEquiv hI_iff hT hST hTℓ φ
        ((starRayClassAut b hS hT_st).toAdditive c) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective c.toMul
  have hc : c = Additive.ofMul (QuotientGroup.mk a) := ha.symm
  rw [hc]
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (New.artinMap (New.OddPart.layerKer ℓ E b) a)
  have h1 := layerCharsDualEquiv_apply hI_iff hT hST hTℓ
    (New.OddPart.layerCharsStar hI_star φ) a x hx.symm
  have hart := artinMap_twistIdeleAut (ℓ := ℓ) (b := b) 1 true hx.symm
  have h2 := layerCharsDualEquiv_apply hI_iff hT hST hTℓ φ (twistIdeleAut b 1 true a)
    ⟨twistConj 1 true x.1, twistConj_mem_layerKer' x.2 1 true⟩ hart
  rw [h1]
  change _ = layerCharsDualEquiv hI_iff hT hST hTℓ φ
    (Additive.ofMul (QuotientGroup.mk (twistIdeleAut b 1 true a)))
  rw [h2]
  refine congrArg φ.1 (Subtype.ext ?_)
  change New.conjGal (x : Gal(New.Ω / E)) = New.conjGal (1 * (x : Gal(New.Ω / E)) * 1⁻¹)
  simp

/-- **Master Minus-Part Duality Equivalence:** restricts `layerCharsDualEquiv` to
`New.OddPart.layerCharsMinus hI_star ≃ₗ[O] rayClassDualMinus ℓ E O b B S T hS hT_st`. -/
def layerCharsMinusDualEquiv {b B : ℕ} {I : Set Gal(New.Ω / E)}
    {S T : Set (FinPlace (layerField ℓ E b))}
    (hI_iff : ∀ x : New.OddPart.layerKer ℓ E b, (x : Gal(New.Ω / E)) ∈ I ↔
      (∃ w ∉ T, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.inertiaGroup (New.OddPart.layerKer ℓ E b) A) ∨
      (∃ w ∈ S, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.decompGroup (New.OddPart.layerKer ℓ E b) A))
    (hT : T.Finite) (hST : Disjoint S T)
    (hTℓ : ∀ w ∈ T, (ℓ : 𝓞 (layerField ℓ E b)) ∉ w.asIdeal)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I)
    (hS : ∀ w, w ∈ S ↔ w.comap (twistAutLayerField b 1 true).toRingHom ∈ S)
    (hT_st : ∀ w, w ∈ T ↔ w.comap (twistAutLayerField b 1 true).toRingHom ∈ T) :
    New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star ≃ₗ[O]
      rayClassDualMinus ℓ E O b B S T hS hT_st := by
  let e := layerCharsDualEquiv (O := O) (B := B) hI_iff hT hST hTℓ
  have hmem : ∀ φ : New.OddPart.layerChars ℓ E O b B I,
      φ ∈ New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star ↔
        e φ ∈ rayClassDualMinus ℓ E O b B S T hS hT_st := by
    intro φ
    constructor
    · intro hφ c
      have h0 : New.OddPart.layerCharsStar hI_star φ + φ = 0 := LinearMap.mem_ker.1 hφ
      have he0 : e (New.OddPart.layerCharsStar hI_star φ) + e φ = 0 := by
        rw [← map_add, h0, map_zero]
      have hc0 := congrArg (fun F : Additive (New.IdeleRayClassGroup (layerField ℓ E b) S T) →+ _ ↦ F c) he0
      change e (New.OddPart.layerCharsStar hI_star φ) c + e φ c = 0 at hc0
      rw [layerCharsDualEquiv_star hI_iff hT hST hTℓ hI_star hS hT_st φ c] at hc0
      exact eq_neg_of_add_eq_zero_left hc0
    · intro hψ
      rw [New.OddPart.layerCharsMinus, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
      apply e.injective
      rw [map_add, map_zero]
      apply AddMonoidHom.ext
      intro c
      change e (New.OddPart.layerCharsStar hI_star φ) c + e φ c = 0
      rw [layerCharsDualEquiv_star hI_iff hT hST hTℓ hI_star hS hT_st φ c, hψ c, neg_add_cancel]
  exact
    { toFun := fun φ ↦ ⟨e φ.1, (hmem φ.1).1 φ.2⟩
      invFun := fun ψ ↦ ⟨e.symm ψ.1, (hmem (e.symm ψ.1)).2 (by simp [ψ.2])⟩
      left_inv := fun φ ↦ Subtype.ext (e.symm_apply_apply φ.1)
      right_inv := fun ψ ↦ Subtype.ext (e.apply_symm_apply ψ.1)
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext (map_add e φ₁.1 φ₂.1)
      map_smul' := fun c φ ↦ Subtype.ext (map_smul e c φ.1) }

/-- `layerCharsMinusDualEquiv` intertwines `layerClassInvAct` with `twistRayClassAut`! -/
theorem layerCharsMinusDualEquiv_layerClassInvAct {b B : ℕ} {I : Set Gal(New.Ω / E)}
    {S T : Set (FinPlace (layerField ℓ E b))}
    (hI_iff : ∀ x : New.OddPart.layerKer ℓ E b, (x : Gal(New.Ω / E)) ∈ I ↔
      (∃ w ∉ T, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.inertiaGroup (New.OddPart.layerKer ℓ E b) A) ∨
      (∃ w ∈ S, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.decompGroup (New.OddPart.layerKer ℓ E b) A))
    (hT : T.Finite) (hST : Disjoint S T)
    (hTℓ : ∀ w ∈ T, (ℓ : 𝓞 (layerField ℓ E b)) ∉ w.asIdeal)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I)
    (hS_star : ∀ w, w ∈ S ↔ w.comap (twistAutLayerField b 1 true).toRingHom ∈ S)
    (hT_star : ∀ w, w ∈ T ↔ w.comap (twistAutLayerField b 1 true).toRingHom ∈ T)
    {p : (ZMod (ℓ ^ b))ˣ × ℤˣ} {g : Gal(New.Ω / E)} {ε : Bool}
    (hp : layerClass ℓ E b g ε = p⁻¹)
    (hSg : ∀ w, w ∈ S ↔ w.comap (twistAutLayerField b g ε).toRingHom ∈ S)
    (hTg : ∀ w, w ∈ T ↔ w.comap (twistAutLayerField b g ε).toRingHom ∈ T)
    (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star)
    (a : (𝔸f (layerField ℓ E b))ˣ) (x : New.OddPart.layerKer ℓ E b)
    (hx : New.artinMap (New.OddPart.layerKer ℓ E b) a = x) :
    layerClassInvAct hI_star p φ x =
      (layerCharsMinusDualEquiv hI_iff hT hST hTℓ hI_star hS_star hT_star φ).1
        ((twistRayClassAut b g ε hSg hTg).toAdditive (Additive.ofMul (QuotientGroup.mk a))) := by
  rw [layerClassInvAct_eq hI_star hp φ x]
  have hart := artinMap_twistIdeleAut (ℓ := ℓ) (b := b) g ε hx
  have h2 := layerCharsDualEquiv_apply (O := O) (B := B) hI_iff hT hST hTℓ φ.1
    (twistIdeleAut b g ε a) ⟨twistConj g ε x.1, twistConj_mem_layerKer' x.2 g ε⟩ hart
  exact h2.symm

/-! ### Exact vanishing-set characterisations on `layerKer ℓ E b` -/

private lemma inertiaAwayFrom_iff_layer (b : ℕ) (𝔮 : FinPlace (maximalRealSubfield E))
    (x : New.OddPart.layerKer ℓ E b) :
    (x : Gal(New.Ω / E)) ∈ inertiaAwayFrom E 𝔮 ↔
      (∃ w ∉ layerPlacesAbove ℓ E b 𝔮, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.inertiaGroup (New.OddPart.layerKer ℓ E b) A) ∨
      (∃ w ∈ (∅ : Set (FinPlace (layerField ℓ E b))), ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.decompGroup (New.OddPart.layerKer ℓ E b) A) := by
  constructor
  · rintro ⟨v, hv, A, hA, hxA⟩
    obtain ⟨w, hwA, hwv⟩ := hA.exists_above (L := layerField ℓ E b)
    refine Or.inl ⟨w, ?_, A, hwA, (mem_inertiaGroup_layerKer_iff A x).2 hxA⟩
    intro hwq
    apply hv
    change v.below (maximalRealSubfield E) = 𝔮
    rw [← hwv]
    exact hwq
  · rintro (⟨w, hw, A, hA, hxA⟩ | ⟨_, hw, _⟩)
    · refine ⟨w.below E, ?_, A, hA.isPlaceOver_below, (mem_inertiaGroup_layerKer_iff A x).1 hxA⟩
      intro hq
      exact hw hq
    · exact hw.elim

private lemma splitInertia_iff_layer (b : ℕ) (x : New.OddPart.layerKer ℓ E b) :
    (x : Gal(New.Ω / E)) ∈ splitInertia ℓ E ↔
      (∃ w ∉ (∅ : Set (FinPlace (layerField ℓ E b))), ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.inertiaGroup (New.OddPart.layerKer ℓ E b) A) ∨
      (∃ w ∈ New.placesDividing (layerField ℓ E b) ℓ, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.decompGroup (New.OddPart.layerKer ℓ E b) A) := by
  constructor
  · rintro (⟨v, hv, A, hA, hxA⟩ | hdec)
    · obtain ⟨w, hwA, _⟩ := hA.exists_above (L := layerField ℓ E b)
      exact Or.inl ⟨w, Set.notMem_empty w, A, hwA, (mem_inertiaGroup_layerKer_iff A x).2 hxA⟩
    · simp only [Set.mem_iUnion] at hdec
      obtain ⟨A, hAℓ, hxA⟩ := hdec
      have hℓ_ne : (ℓ : New.Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
      obtain ⟨w, hwA⟩ := New.exists_isPlaceOver_of_val_ne_one (layerField ℓ E b) hℓ_ne hAℓ.ne
      have hwℓ : w ∈ New.placesDividing (layerField ℓ E b) ℓ :=
        (hwA.valuation_natCast_lt_one_iff).1 hAℓ
      exact Or.inr ⟨w, hwℓ, A, hwA, (mem_decompGroup_layerKer_iff A x).2 hxA⟩
  · rintro (⟨w, _, A, hA, hxA⟩ | ⟨w, hwℓ, A, hA, hxA⟩)
    · by_cases hw : w.below E ∈ New.placesDividing E ℓ
      · right
        simp only [Set.mem_iUnion]
        exact ⟨A, (hA.isPlaceOver_below.valuation_natCast_lt_one_iff).2 hw, hxA.1⟩
      · left
        exact ⟨w.below E, hw, A, hA.isPlaceOver_below, (mem_inertiaGroup_layerKer_iff A x).1 hxA⟩
    · right
      simp only [Set.mem_iUnion]
      exact ⟨A, (hA.valuation_natCast_lt_one_iff).2 hwℓ, (mem_decompGroup_layerKer_iff A x).1 hxA⟩

private lemma raySplitInertia_iff_layer (b : ℕ) (𝔮 : FinPlace (maximalRealSubfield E))
    (x : New.OddPart.layerKer ℓ E b) :
    (x : Gal(New.Ω / E)) ∈ raySplitInertia ℓ E 𝔮 ↔
      (∃ w ∉ layerPlacesAbove ℓ E b 𝔮, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.inertiaGroup (New.OddPart.layerKer ℓ E b) A) ∨
      (∃ w ∈ New.placesDividing (layerField ℓ E b) ℓ, ∃ A : New.ClosurePlace, New.IsPlaceOver A w ∧
          x ∈ New.decompGroup (New.OddPart.layerKer ℓ E b) A) := by
  constructor
  · rintro (hine | hdec)
    · rcases (inertiaAwayFrom_iff_layer b 𝔮 x).1 hine with h | ⟨_, hw, _⟩
      · exact Or.inl h
      · exact hw.elim
    · simp only [Set.mem_iUnion] at hdec
      obtain ⟨A, hAℓ, hxA⟩ := hdec
      have hℓ_ne : (ℓ : New.Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
      obtain ⟨w, hwA⟩ := New.exists_isPlaceOver_of_val_ne_one (layerField ℓ E b) hℓ_ne hAℓ.ne
      have hwℓ : w ∈ New.placesDividing (layerField ℓ E b) ℓ :=
        (hwA.valuation_natCast_lt_one_iff).1 hAℓ
      exact Or.inr ⟨w, hwℓ, A, hwA, (mem_decompGroup_layerKer_iff A x).2 hxA⟩
  · rintro (⟨w, hw, A, hA, hxA⟩ | ⟨w, hwℓ, A, hA, hxA⟩)
    · exact Or.inl ((inertiaAwayFrom_iff_layer b 𝔮 x).2 (Or.inl ⟨w, hw, A, hA, hxA⟩))
    · right
      simp only [Set.mem_iUnion]
      exact ⟨A, (hA.valuation_natCast_lt_one_iff).2 hwℓ, (mem_decompGroup_layerKer_iff A x).1 hxA⟩

/-! ### Node D1: `StrongBrumerStarkStatement` (`inertiaAwayFrom E 𝔮` ↔ `Hom^-(Cl^T(H_b), O/ℓ^B)`) -/

/-- **Node D1 (`StrongBrumerStarkStatement`, Dasgupta–Kakde Thm 1.3):**
for any prime `𝔮` of `E⁺` not dividing `ℓ`, canonical `O`-linear isomorphism between
`New.OddPart.layerCharsMinus (inertiaAwayFrom_star 𝔮)` and
`rayClassDualMinus ℓ E O b B ∅ (layerPlacesAbove ℓ E b 𝔮)`. -/
def layerCharsMinus_inertiaAwayFrom_equiv {b B : ℕ}
    {𝔮 : FinPlace (maximalRealSubfield E)}
    (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal) :
    New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
        (inertiaAwayFrom_star 𝔮) ≃ₗ[O]
      rayClassDualMinus ℓ E O b B ∅ (layerPlacesAbove ℓ E b 𝔮)
        (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮) :=
  layerCharsMinusDualEquiv
    (inertiaAwayFrom_iff_layer b 𝔮)
    (finite_layerPlacesAbove b 𝔮)
    (Set.empty_disjoint _)
    (layerPlacesAbove_not_dvd h𝔮)
    (inertiaAwayFrom_star 𝔮)
    (empty_stable_twist b 1 true)
    (layerPlacesAbove_stable_twist b 1 true 𝔮)

/-- **Node D1 Galois equivariance:** `layerCharsMinus_inertiaAwayFrom_equiv` intertwines
`New.OddPart.layerMinusConj ... g` with precomposition by `galRayClassAut b g⁻¹`. -/
theorem layerCharsMinus_inertiaAwayFrom_equiv_conj {b B : ℕ}
    {𝔮 : FinPlace (maximalRealSubfield E)}
    (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)
    (g : Gal(New.Ω / E))
    (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
      (inertiaAwayFrom_star 𝔮))
    (c : Additive (New.IdeleRayClassGroup (layerField ℓ E b) ∅ (layerPlacesAbove ℓ E b 𝔮))) :
    (layerCharsMinus_inertiaAwayFrom_equiv (O := O) (B := B) h𝔮
        (New.OddPart.layerMinusConj (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮) g φ)).1 c =
      (layerCharsMinus_inertiaAwayFrom_equiv (O := O) (B := B) h𝔮 φ).1
        ((galRayClassAut b g⁻¹ (empty_stable_twist b g⁻¹ false)
          (layerPlacesAbove_stable_twist b g⁻¹ false 𝔮)).toAdditive c) :=
  layerCharsDualEquiv_conj
    (inertiaAwayFrom_iff_layer b 𝔮)
    (finite_layerPlacesAbove b 𝔮)
    (Set.empty_disjoint _)
    (layerPlacesAbove_not_dvd h𝔮)
    g (inertiaAwayFrom_conj 𝔮 g)
    (empty_stable_twist b g⁻¹ false)
    (layerPlacesAbove_stable_twist b g⁻¹ false 𝔮)
    φ.1 c

/-! ### Node D2: `LocalizedAnnihilationStatement` (`splitInertia ℓ E` ↔ `Hom^-(Cl(𝓞_{H_b}[1/ℓ]), O/ℓ^B)`) -/

/-- **Node D2 (`LocalizedAnnihilationStatement`, DKSW Thm 1.2):**
canonical `O`-linear isomorphism between `New.OddPart.layerCharsMinus (splitInertia_star ℓ E)`
and `rayClassDualMinus ℓ E O b B (New.placesDividing (layerField ℓ E b) ℓ) ∅`.
Combined with `New.ideleRayClassGroupEmptyRayEquiv`, this identifies `layerCharsMinus` on
`splitInertia ℓ E` with `Hom^-(Cl(𝓞_{H_b}[1/ℓ]), O / ℓ^B)`. -/
def layerCharsMinus_splitInertia_equiv (b B : ℕ) :
    New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
        (splitInertia_star ℓ E) ≃ₗ[O]
      rayClassDualMinus ℓ E O b B (New.placesDividing (layerField ℓ E b) ℓ) ∅
        (placesDividing_stable_twist b 1 true) (empty_stable_twist b 1 true) :=
  layerCharsMinusDualEquiv
    (splitInertia_iff_layer b)
    Set.finite_empty
    (Set.disjoint_empty _)
    (fun _ h ↦ h.elim)
    (splitInertia_star ℓ E)
    (placesDividing_stable_twist b 1 true)
    (empty_stable_twist b 1 true)

/-- **Node D2 Galois equivariance:** `layerCharsMinus_splitInertia_equiv` intertwines
`layerClassInvAct (splitInertia_star ℓ E) p` with `twistRayClassAut b g ε`. -/
theorem layerCharsMinus_splitInertia_equiv_layerClassInvAct {b B : ℕ}
    {p : (ZMod (ℓ ^ b))ˣ × ℤˣ} {g : Gal(New.Ω / E)} {ε : Bool}
    (hp : layerClass ℓ E b g ε = p⁻¹)
    (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
      (splitInertia_star ℓ E))
    (a : (𝔸f (layerField ℓ E b))ˣ) (x : New.OddPart.layerKer ℓ E b)
    (hx : New.artinMap (New.OddPart.layerKer ℓ E b) a = x) :
    layerClassInvAct (splitInertia_star ℓ E) p φ x =
      (layerCharsMinus_splitInertia_equiv (O := O) b B φ).1
        ((twistRayClassAut b g ε (placesDividing_stable_twist b g ε)
          (empty_stable_twist b g ε)).toAdditive (Additive.ofMul (QuotientGroup.mk a))) :=
  layerCharsMinusDualEquiv_layerClassInvAct
    (splitInertia_iff_layer b) Set.finite_empty (Set.disjoint_empty _) (fun _ h ↦ h.elim)
    (splitInertia_star ℓ E)
    (placesDividing_stable_twist b 1 true) (empty_stable_twist b 1 true)
    hp (placesDividing_stable_twist b g ε) (empty_stable_twist b g ε) φ a x hx

/-! ### Node D2-ray: `RayLocalizedAnnihilationStatement` (`raySplitInertia ℓ E 𝔮` ↔ `Hom^-(Cl_{S_ℓ}^T(H_b), O/ℓ^B)`) -/

/-- **Node D2-ray (`DyadicRayClassModule.RayLocalizedAnnihilationStatement` & `RitterWeissIdeles`):**
for any prime `𝔮` of `E⁺` not dividing `ℓ`, canonical `O`-linear isomorphism between
`New.OddPart.layerCharsMinus (raySplitInertia_star ℓ 𝔮)` and
`rayClassDualMinus ℓ E O b B (New.placesDividing (layerField ℓ E b) ℓ) (layerPlacesAbove ℓ E b 𝔮)`. -/
def layerCharsMinus_raySplitInertia_equiv {b B : ℕ}
    {𝔮 : FinPlace (maximalRealSubfield E)}
    (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal) :
    New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
        (raySplitInertia_star ℓ 𝔮) ≃ₗ[O]
      rayClassDualMinus ℓ E O b B
        (New.placesDividing (layerField ℓ E b) ℓ) (layerPlacesAbove ℓ E b 𝔮)
        (placesDividing_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮) :=
  layerCharsMinusDualEquiv
    (raySplitInertia_iff_layer b 𝔮)
    (finite_layerPlacesAbove b 𝔮)
    (disjoint_placesDividing_layerPlacesAbove h𝔮)
    (layerPlacesAbove_not_dvd h𝔮)
    (raySplitInertia_star ℓ 𝔮)
    (placesDividing_stable_twist b 1 true)
    (layerPlacesAbove_stable_twist b 1 true 𝔮)

/-- **Node D2-ray Galois equivariance:** `layerCharsMinus_raySplitInertia_equiv` intertwines
`layerClassInvAct (raySplitInertia_star ℓ 𝔮) p` with `twistRayClassAut b g ε`. -/
theorem layerCharsMinus_raySplitInertia_equiv_layerClassInvAct {b B : ℕ}
    {𝔮 : FinPlace (maximalRealSubfield E)}
    (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)
    {p : (ZMod (ℓ ^ b))ˣ × ℤˣ} {g : Gal(New.Ω / E)} {ε : Bool}
    (hp : layerClass ℓ E b g ε = p⁻¹)
    (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
      (raySplitInertia_star ℓ 𝔮))
    (a : (𝔸f (layerField ℓ E b))ˣ) (x : New.OddPart.layerKer ℓ E b)
    (hx : New.artinMap (New.OddPart.layerKer ℓ E b) a = x) :
    layerClassInvAct (raySplitInertia_star ℓ 𝔮) p φ x =
      (layerCharsMinus_raySplitInertia_equiv (O := O) (B := B) h𝔮 φ).1
        ((twistRayClassAut b g ε (placesDividing_stable_twist b g ε)
          (layerPlacesAbove_stable_twist b g ε 𝔮)).toAdditive
            (Additive.ofMul (QuotientGroup.mk a))) :=
  layerCharsMinusDualEquiv_layerClassInvAct
    (raySplitInertia_iff_layer b 𝔮)
    (finite_layerPlacesAbove b 𝔮)
    (disjoint_placesDividing_layerPlacesAbove h𝔮)
    (layerPlacesAbove_not_dvd h𝔮)
    (raySplitInertia_star ℓ 𝔮)
    (placesDividing_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮)
    hp (placesDividing_stable_twist b g ε) (layerPlacesAbove_stable_twist b g ε 𝔮) φ a x hx

end LayerDuality

/-! ## Section 5: Direct `D1 ↔ M6` (`New.BrumerStark`) equivariance and complex conjugation -/

section BrumerStarkD1Equivariance

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω]

private lemma twistIdeleAut_locIdele_uniformizer_equiv {b : ℕ} (g : Gal(New.Ω / E)) (ε : Bool)
    {T : Set (FinPlace (layerField ℓ E b))}
    (hT_st : ∀ w, w ∈ T ↔ w.comap (twistAutLayerField b g ε).toRingHom ∈ T)
    {w : FinPlace (layerField ℓ E b)} (hw : w ∉ T) :
    let σ := twistAutLayerField b g ε
    let v := New.BrumerStark.primeAct (G := layerField ℓ E b ≃+* layerField ℓ E b) σ w
    QuotientGroup.mk
        (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup (layerField ℓ E b) ∅ T)
        (twistIdeleAut b g ε (New.locIdele w (New.uniformizer w))) =
      QuotientGroup.mk
        (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup (layerField ℓ E b) ∅ T)
        (New.locIdele v (New.uniformizer v)) := by
  intro σ v
  rw [QuotientGroup.eq]
  refine Subgroup.mem_sup_right ?_
  have hv_comap : FinPlace.comap σ.toRingHom v = w := primeAct_ringAut_comap σ w
  have hv_notT : v ∉ T := fun hvT ↦ hw (hv_comap ▸ (hT_st v).1 hvT)
  have hsurj : Function.Surjective σ.toRingHom := σ.surjective
  have h_inv_val (a : (𝔸f (layerField ℓ E b))ˣ) (z : FinPlace (layerField ℓ E b)) :
      (a⁻¹ : (𝔸f (layerField ℓ E b))ˣ).val z * a.val z = 1 :=
    congrArg (fun x : 𝔸f (layerField ℓ E b) ↦ x z) a.inv_val
  have h_loc_eq (z : FinPlace (layerField ℓ E b)) :
      (twistIdeleAut b g ε (New.locIdele w (New.uniformizer w))).val z =
        New.locMap σ.toRingHom rfl ((New.locIdele w (New.uniformizer w)).val (z.comap σ.toRingHom)) :=
    New.adeleMap_apply σ.toRingHom rfl _
  have h_comap_eq_iff (z : FinPlace (layerField ℓ E b)) : z.comap σ.toRingHom = w ↔ z = v := by
    constructor
    · intro hz
      have := congrArg (New.BrumerStark.primeAct (G := layerField ℓ E b ≃+* layerField ℓ E b) σ) hz
      rw [comap_ringAut_eq_primeAct_symm σ z, New.BrumerStark.primeAct_apply_inv] at this
      exact this
    · rintro rfl; exact hv_comap
  refine ⟨fun z hz ↦ ?_, fun z _ ↦ ?_⟩
  · have hzv : z ≠ v := fun h ↦ hv_notT (h ▸ hz)
    have hzc : z.comap σ.toRingHom ≠ w := fun h ↦ hzv ((h_comap_eq_iff z).1 h)
    have h1 : (twistIdeleAut b g ε (New.locIdele w (New.uniformizer w))).val z = 1 := by
      rw [h_loc_eq z, New.locIdele_apply_of_ne hzc, map_one]
    have h1_inv : ((twistIdeleAut b g ε (New.locIdele w (New.uniformizer w)))⁻¹).val z = 1 := by
      have hm := h_inv_val (twistIdeleAut b g ε (New.locIdele w (New.uniformizer w))) z
      rwa [h1, mul_one] at hm
    have h2 : (New.locIdele v (New.uniformizer v)).val z = 1 := New.locIdele_apply_of_ne hzv _
    change Valued.v (((twistIdeleAut b g ε (New.locIdele w (New.uniformizer w)))⁻¹).val z *
      (New.locIdele v (New.uniformizer v)).val z - 1) < 1
    rw [h1_inv, h2, mul_one, sub_self, map_zero]
    exact zero_lt_one
  · by_cases hzv : z = v
    · subst hzv
      have h1 : Valued.v ((twistIdeleAut b g ε (New.locIdele w (New.uniformizer w))).val v) =
          WithZero.exp (-1 : ℤ) := by
        rw [h_loc_eq v, New.v_locMap_eq_of_surjective σ.toRingHom rfl hsurj, hv_comap,
          New.locIdele_apply_self, New.v_uniformizer]
      have h2 : Valued.v ((New.locIdele v (New.uniformizer v)).val v) = WithZero.exp (-1 : ℤ) := by
        rw [New.locIdele_apply_self, New.v_uniformizer]
      change Valued.v (((twistIdeleAut b g ε (New.locIdele w (New.uniformizer w)))⁻¹).val v *
        (New.locIdele v (New.uniformizer v)).val v) = 1
      rw [map_mul, h2, ← h1, ← map_mul,
        h_inv_val (twistIdeleAut b g ε (New.locIdele w (New.uniformizer w))) v, map_one]
    · have hzc : z.comap σ.toRingHom ≠ w := fun h ↦ hzv ((h_comap_eq_iff z).1 h)
      have h1 : (twistIdeleAut b g ε (New.locIdele w (New.uniformizer w))).val z = 1 := by
        rw [h_loc_eq z, New.locIdele_apply_of_ne hzc, map_one]
      have h1_inv : ((twistIdeleAut b g ε (New.locIdele w (New.uniformizer w)))⁻¹).val z = 1 := by
        have hm := h_inv_val (twistIdeleAut b g ε (New.locIdele w (New.uniformizer w))) z
        rwa [h1, mul_one] at hm
      have h2 : (New.locIdele v (New.uniformizer v)).val z = 1 := New.locIdele_apply_of_ne hzv _
      change Valued.v (((twistIdeleAut b g ε (New.locIdele w (New.uniformizer w)))⁻¹).val z *
        (New.locIdele v (New.uniformizer v)).val z) = 1
      rw [h1_inv, h2, mul_one, map_one]

/-- **`ideleRayClassGroupEmptyEquivBrumerStark` is `Gal(H_b / E⁺)`-equivariant:**
it intertwines `twistRayClassAut b g ε` with `brumerStarkRayClassAut (twistAutLayerField b g ε)`. -/
theorem ideleRayClassGroupEmptyEquivBrumerStark_twistRayClassAut {b : ℕ}
    (g : Gal(New.Ω / E)) (ε : Bool)
    {T : Set (FinPlace (layerField ℓ E b))} (hT : T.Finite)
    (hT_st : ∀ w, w ∈ T ↔ w.comap (twistAutLayerField b g ε).toRingHom ∈ T)
    (x : Additive (New.IdeleRayClassGroup (layerField ℓ E b) ∅ T)) :
    ideleRayClassGroupEmptyEquivBrumerStark hT
        ((twistRayClassAut b g ε (empty_stable_twist b g ε) hT_st).toAdditive x) =
      brumerStarkRayClassAut (twistAutLayerField b g ε) hT_st
        (ideleRayClassGroupEmptyEquivBrumerStark hT x) := by
  let e := ideleRayClassGroupEmptyEquivBrumerStark (H := layerField ℓ E b) hT
  let σ := twistAutLayerField b g ε
  -- Equivalently, prove `twistRayClassAut (e.symm q) = e.symm (brumerStarkRayClassAut σ q)` for all `q`.
  suffices hsymm : ∀ q : New.BrumerStark.divisorsOff (layerField ℓ E b) T ⧸
      New.BrumerStark.principalDivisors (layerField ℓ E b) T,
      (twistRayClassAut b g ε (empty_stable_twist b g ε) hT_st).toAdditive (e.symm q) =
        e.symm (brumerStarkRayClassAut σ hT_st q) by
    have := congrArg e (hsymm (e x))
    simpa [e] using this
  intro q
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  -- Reduce to equality of two additive homs on `divisorsOff`.
  let lhs : New.BrumerStark.divisorsOff (layerField ℓ E b) T →+
      Additive (New.IdeleRayClassGroup (layerField ℓ E b) ∅ T) :=
    (twistRayClassAut b g ε (empty_stable_twist b g ε) hT_st).toAdditive.toAddMonoidHom.comp
      (e.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' _))
  let rhs : New.BrumerStark.divisorsOff (layerField ℓ E b) T →+
      Additive (New.IdeleRayClassGroup (layerField ℓ E b) ∅ T) :=
    e.symm.toAddMonoidHom.comp ((brumerStarkRayClassAut σ hT_st).toAddMonoidHom.comp
      (QuotientAddGroup.mk' _))
  change lhs d = rhs d
  -- Both sides factor through `divisorsOffEquivBrumerStark T`, so check on `Finsupp.single ⟨w, hw⟩ 1`.
  have hgen : lhs.comp (divisorsOffEquivBrumerStark T).toAddMonoidHom =
      rhs.comp (divisorsOffEquivBrumerStark T).toAddMonoidHom := by
    apply Finsupp.addHom_ext
    intro ⟨w, hw⟩ n
    have hwT : w ∉ T := fun h ↦ hw (Or.inr h)
    have hsmul : ∀ (f : New.DivisorsOff (layerField ℓ E b) (∅ ∪ T) →+
        Additive (New.IdeleRayClassGroup (layerField ℓ E b) ∅ T)),
        f (Finsupp.single ⟨w, hw⟩ n) = n • f (Finsupp.single ⟨w, hw⟩ 1) := fun f ↦ by
      rw [← map_zsmul, Finsupp.smul_single, _root_.smul_eq_mul, mul_one]
    rw [hsmul, hsmul]
    congr 1
    -- Left side: `twistRayClassAut (mk (locIdele w (uniformizer w)))`.
    have hlhs : lhs (divisorsOffEquivBrumerStark T (Finsupp.single ⟨w, hw⟩ 1)) =
        Additive.ofMul (QuotientGroup.mk
          (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup (layerField ℓ E b) ∅ T)
          (twistIdeleAut b g ε (New.locIdele w (New.uniformizer w)))) := by
      have he1 : e.symm (QuotientAddGroup.mk
          (divisorsOffEquivBrumerStark T (Finsupp.single ⟨w, hw⟩ 1))) =
          Additive.ofMul (QuotientGroup.mk
            (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup (layerField ℓ E b) ∅ T)
            (New.locIdele w (New.uniformizer w))) := by
        change (New.ideleRayClassGroupEquivIdeal hT (Set.empty_disjoint T)).symm
          (QuotientAddGroup.mk ((divisorsOffEquivBrumerStark T).symm
            (divisorsOffEquivBrumerStark T (Finsupp.single ⟨w, hw⟩ 1)))) = _
        rw [AddEquiv.symm_apply_apply]
        exact New.ideleRayClassGroupEquivIdeal_symm_mk_single hT (Set.empty_disjoint T) ⟨w, hw⟩
      change (twistRayClassAut b g ε (empty_stable_twist b g ε) hT_st).toAdditive
        (e.symm (QuotientAddGroup.mk (divisorsOffEquivBrumerStark T (Finsupp.single ⟨w, hw⟩ 1)))) = _
      rw [he1]
      rfl
    -- Right side: `mk (locIdele (primeAct σ w) (uniformizer (primeAct σ w)))`.
    let v := New.BrumerStark.primeAct (G := layerField ℓ E b ≃+* layerField ℓ E b) σ w
    have hv_notT : v ∉ T := fun hvT ↦ hwT ((primeAct_ringAut_comap σ w) ▸ (hT_st v).1 hvT)
    have hv_compl : v ∈ (∅ ∪ T)ᶜ := by simp [hv_notT]
    have hdiv_single : (⟨New.BrumerStark.divAct (G := layerField ℓ E b ≃+* layerField ℓ E b) σ
          (divisorsOffEquivBrumerStark T (Finsupp.single ⟨w, hw⟩ 1)).1,
        divAct_mem_divisorsOff_of_stable σ hT_st
          (divisorsOffEquivBrumerStark T (Finsupp.single ⟨w, hw⟩ 1)).2⟩ :
          New.BrumerStark.divisorsOff (layerField ℓ E b) T) =
        divisorsOffEquivBrumerStark T (Finsupp.single ⟨v, hv_compl⟩ 1) := by
      apply Subtype.ext
      ext z
      have hz_eq : z = New.BrumerStark.primeAct (G := layerField ℓ E b ≃+* layerField ℓ E b) σ
          (New.BrumerStark.primeAct (G := layerField ℓ E b ≃+* layerField ℓ E b) σ⁻¹ z) :=
        (New.BrumerStark.primeAct_apply_inv (G := layerField ℓ E b ≃+* layerField ℓ E b) σ z).symm
      conv_lhs => rw [hz_eq]
      change New.BrumerStark.divAct (G := layerField ℓ E b ≃+* layerField ℓ E b) σ _
        (New.BrumerStark.primeAct (G := layerField ℓ E b ≃+* layerField ℓ E b) σ _) = _
      rw [New.BrumerStark.divAct_apply]
      change (Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩ (Finsupp.single ⟨w, hw⟩ 1))
          (New.BrumerStark.primeAct (G := layerField ℓ E b ≃+* layerField ℓ E b) σ⁻¹ z) =
        (Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩ (Finsupp.single ⟨v, hv_compl⟩ 1)) z
      rw [Finsupp.embDomain_single, Finsupp.embDomain_single]
      simp only [Function.Embedding.coeFn_mk]
      by_cases hzv : v = z
      · subst hzv
        dsimp only [v]
        rw [New.BrumerStark.primeAct_inv_apply]
        simp
      · have hne : w ≠ New.BrumerStark.primeAct (G := layerField ℓ E b ≃+* layerField ℓ E b) σ⁻¹ z := by
          intro h
          apply hzv
          dsimp only [v]
          rw [h, New.BrumerStark.primeAct_apply_inv]
        simp [hzv, hne]
    have hrhs : rhs (divisorsOffEquivBrumerStark T (Finsupp.single ⟨w, hw⟩ 1)) =
        Additive.ofMul (QuotientGroup.mk
          (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup (layerField ℓ E b) ∅ T)
          (New.locIdele v (New.uniformizer v))) := by
      change e.symm (brumerStarkRayClassAut σ hT_st (QuotientAddGroup.mk _)) = _
      rw [brumerStarkRayClassAut_mk, hdiv_single]
      change (New.ideleRayClassGroupEquivIdeal hT (Set.empty_disjoint T)).symm
        (QuotientAddGroup.mk ((divisorsOffEquivBrumerStark T).symm
          (divisorsOffEquivBrumerStark T (Finsupp.single ⟨v, hv_compl⟩ 1)))) = _
      rw [AddEquiv.symm_apply_apply]
      exact New.ideleRayClassGroupEquivIdeal_symm_mk_single hT (Set.empty_disjoint T) ⟨v, hv_compl⟩
    change lhs (divisorsOffEquivBrumerStark T (Finsupp.single ⟨w, hw⟩ 1)) =
      rhs (divisorsOffEquivBrumerStark T (Finsupp.single ⟨w, hw⟩ 1))
    rw [hlhs, hrhs]
    exact congrArg Additive.ofMul (twistIdeleAut_locIdele_uniformizer_equiv g ε hT_st hwT)
  have := DFunLike.congr_fun hgen ((divisorsOffEquivBrumerStark T).symm d)
  simpa using this

omit [IsCMField E] in
/-- `layerField ℓ E b` is generated over `E` by the `ℓ ^ b`-th roots of unity in `Ω`. -/
theorem layerField_eq_adjoin_rootsOfUnity (b : ℕ) :
    layerField ℓ E b = IntermediateField.adjoin E {z : New.Ω | z ^ (ℓ ^ b) = 1} := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  let L : IntermediateField E New.Ω := IntermediateField.adjoin E {z : New.Ω | z ^ (ℓ ^ b) = 1}
  have hfix : IntermediateField.fixingSubgroup (E := New.Ω) L = New.OddPart.layerKer ℓ E b := by
    ext g
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hg
      change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g = 1
      rw [New.cyclotomicCharMod_eq_one_iff]
      intro y hy
      have hy_pow : (y.toMul : New.Ω) ^ (ℓ ^ b) = 1 := by
        have h1 : (y.toMul : New.Ωˣ) ^ (ℓ ^ b) = 1 := by
          have : Additive.ofMul (y.toMul ^ (ℓ ^ b)) = 0 := by simpa [ofMul_pow] using hy
          exact ofMul_eq_zero.1 this
        exact congrArg Units.val h1
      have hgy : g • (y.toMul : New.Ω) = (y.toMul : New.Ω) :=
        hg (y.toMul : New.Ω) (IntermediateField.subset_adjoin E _ hy_pow)
      exact Additive.toMul.injective (Units.ext hgy)
    · intro hg z hz
      have h_le : L ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
        rw [IntermediateField.adjoin_le_iff]
        intro w hw ⟨k, hk⟩
        have hw0 : w ≠ 0 := fun h0 ↦ by
          have : (0 : New.Ω) ^ (ℓ ^ b) = 1 := h0 ▸ hw
          rw [zero_pow (NeZero.ne (ℓ ^ b))] at this
          exact zero_ne_one this
        let y : New.DiscreteUnits New.Ω := Additive.ofMul (Units.mk0 w hw0)
        have hy : (ℓ ^ b) • y = 0 := by
          change Additive.ofMul ((Units.mk0 w hw0) ^ (ℓ ^ b)) = 0
          rw [ofMul_eq_zero]
          exact Units.ext hw
        have hgy_u := (New.cyclotomicCharMod_eq_one_iff (Γ := Gal(New.Ω / E))
          (Ω := New.Ω) (N := ℓ ^ b) (g := g)).1 hg y hy
        have hgw : g • w = w := congrArg (fun u : New.DiscreteUnits New.Ω ↦ (u.toMul : New.Ω)) hgy_u
        change k • w = w
        obtain ⟨n, rfl⟩ := hk
        dsimp only
        induction n with
        | zero => simp
        | succ n ih => rw [zpow_add_one, mul_smul, hgw, ih]
        | pred n ih =>
          have hginv : g⁻¹ • w = w := by
            conv_lhs => rw [← hgw]
            rw [inv_smul_smul]
          rw [zpow_sub_one, mul_smul, hginv, ih]
      exact h_le hz ⟨g, Subgroup.mem_zpowers g⟩
  change New.fixedFieldOf (New.OddPart.layerKer ℓ E b) = L
  rw [← hfix]
  exact New.fixedFieldOf_fixingSubgroup (Γ := Gal(New.Ω / E)) L

/-- Complex conjugation `twistAutLayerField b 1 true` acts as `starRingEnd ℂ` in EVERY complex
embedding `φ : layerField ℓ E b →+* ℂ` (directly discharging `erh-28`'s `hc` in `ClassDualProjection`!). -/
theorem twistAutLayerField_star_complexEmbedding (b : ℕ)
    (φ : layerField ℓ E b →+* ℂ) (x : layerField ℓ E b) :
    φ (twistAutLayerField b 1 true x) = starRingEnd ℂ (φ x) := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  let S : IntermediateField E New.Ω :=
    { carrier := {z : New.Ω | ∃ hz : z ∈ layerField ℓ E b,
        φ (twistAutLayerField b 1 true ⟨z, hz⟩) = starRingEnd ℂ (φ ⟨z, hz⟩)}
      mul_mem' := by
        rintro u v ⟨hu, hu_eq⟩ ⟨hv, hv_eq⟩
        refine ⟨mul_mem hu hv, ?_⟩
        have hmul : (⟨u * v, mul_mem hu hv⟩ : layerField ℓ E b) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
        rw [hmul, map_mul, map_mul, map_mul, map_mul, hu_eq, hv_eq]
      one_mem' := ⟨one_mem _, by
        change φ (twistAutLayerField b 1 true 1) = starRingEnd ℂ (φ 1)
        simp⟩
      add_mem' := by
        rintro u v ⟨hu, hu_eq⟩ ⟨hv, hv_eq⟩
        refine ⟨add_mem hu hv, ?_⟩
        have hadd : (⟨u + v, add_mem hu hv⟩ : layerField ℓ E b) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
        rw [hadd, map_add, map_add, map_add, map_add, hu_eq, hv_eq]
      zero_mem' := ⟨zero_mem _, by
        change φ (twistAutLayerField b 1 true 0) = starRingEnd ℂ (φ 0)
        simp⟩
      inv_mem' := by
        rintro u ⟨hu, hu_eq⟩
        refine ⟨inv_mem hu, ?_⟩
        have hinv : (⟨u⁻¹, inv_mem hu⟩ : layerField ℓ E b) = ⟨u, hu⟩⁻¹ := rfl
        rw [hinv, map_inv₀, map_inv₀, map_inv₀, map_inv₀, hu_eq]
      algebraMap_mem' := fun a ↦ by
        refine ⟨algebraMap_mem (layerField ℓ E b) a, ?_⟩
        have hst : twistAutLayerField b 1 true ⟨algebraMap E New.Ω a, algebraMap_mem _ a⟩ =
            algebraMap E (layerField ℓ E b) (star a) := by
          apply Subtype.ext
          change New.cmConj ((1 : Gal(New.Ω / E)) • algebraMap E New.Ω a) =
            algebraMap E New.Ω (star a)
          rw [one_smul, New.cmConj_algebraMap]
        rw [hst]
        exact New.map_star_complex (φ.comp (algebraMap E (layerField ℓ E b))) a }
  have hle : layerField ℓ E b ≤ S := by
    rw [layerField_eq_adjoin_rootsOfUnity b, IntermediateField.adjoin_le_iff]
    intro z hz
    have hz_mem : z ∈ layerField ℓ E b := by
      rw [layerField_eq_adjoin_rootsOfUnity b]
      exact IntermediateField.subset_adjoin E _ hz
    refine ⟨hz_mem, ?_⟩
    have hcm_inv : New.cmConj z = z⁻¹ := by
      obtain ⟨j, hj⟩ : ∃ j : New.Ω →+* ℂ, ∀ y : New.Ω, j (New.cmConj y) = star (j y) :=
        New.isComplexConj_cmConj
      have hj_pow : j z ^ (ℓ ^ b) = 1 := by rw [← map_pow, hz, map_one]
      have hnorm : ‖j z‖ = 1 := by
        have h1 : ‖j z‖ ^ (ℓ ^ b) = 1 := by rw [← norm_pow, hj_pow, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (ℓ ^ b))).1 h1
      have hstar : star (j z) = (j z)⁻¹ := by
        have hm : j z * starRingEnd ℂ (j z) = 1 := by
          rw [Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
        exact eq_inv_of_mul_eq_one_right hm
      exact j.injective (by rw [hj, hstar, map_inv₀])
    have htw : twistAutLayerField b 1 true ⟨z, hz_mem⟩ = (⟨z, hz_mem⟩ : layerField ℓ E b)⁻¹ := by
      apply Subtype.ext
      change New.cmConj ((1 : Gal(New.Ω / E)) • z) = z⁻¹
      rw [one_smul, hcm_inv]
    rw [htw, map_inv₀]
    have hφ_pow : φ ⟨z, hz_mem⟩ ^ (ℓ ^ b) = 1 := by
      rw [← map_pow]
      have h1 : (⟨z, hz_mem⟩ : layerField ℓ E b) ^ (ℓ ^ b) = 1 := Subtype.ext hz
      rw [h1, map_one]
    have hnorm : ‖φ ⟨z, hz_mem⟩‖ = 1 := by
      have h1 : ‖φ ⟨z, hz_mem⟩‖ ^ (ℓ ^ b) = 1 := by rw [← norm_pow, hφ_pow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (ℓ ^ b))).1 h1
    have hm : φ ⟨z, hz_mem⟩ * starRingEnd ℂ (φ ⟨z, hz_mem⟩) = 1 := by
      rw [Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
    exact (eq_inv_of_mul_eq_one_right hm).symm
  obtain ⟨_, hx_eq⟩ := hle x.2
  exact hx_eq

theorem twistAutLayerField_star_mul_self (b : ℕ) :
    twistAutLayerField (ℓ := ℓ) (E := E) b 1 true * twistAutLayerField b 1 true = 1 := by
  apply RingEquiv.ext
  intro x
  apply Subtype.ext
  change New.cmConj ((1 : Gal(New.Ω / E)) • New.cmConj ((1 : Gal(New.Ω / E)) • x.1)) = x.1
  simp

theorem twistAutLayerField_comm_star (b : ℕ) (g : Gal(New.Ω / E)) :
    twistAutLayerField (ℓ := ℓ) (E := E) b g false * twistAutLayerField b 1 true =
      twistAutLayerField b 1 true * twistAutLayerField b g false := by
  apply RingEquiv.ext
  intro x
  apply Subtype.ext
  change g • New.cmConj ((1 : Gal(New.Ω / E)) • x.1) = New.cmConj ((1 : Gal(New.Ω / E)) • (g • x.1))
  rw [one_smul, one_smul]
  have h1 : New.cmConj (New.conjGal g • x.1) = g • New.cmConj x.1 := New.cmConj_conjGal_smul g x.1
  rw [← h1]
  congr 1
  have hk : g⁻¹ * New.conjGal g ∈ New.OddPart.layerKer ℓ E b := by
    have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
    change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (g⁻¹ * New.conjGal g) = 1
    rw [New.cyclotomicCharMod_prime_pow_eq]
    simp
  have hfix : (g⁻¹ * New.conjGal g) • x.1 = x.1 := x.2 ⟨_, hk⟩
  calc New.conjGal g • x.1 = g • ((g⁻¹ * New.conjGal g) • x.1) := by
        rw [← mul_smul, _root_.mul_inv_cancel_left]
    _ = g • x.1 := by rw [hfix]

/-- Minus-part characters on `New.BrumerStark`'s ray class group
`divisorsOff H_b T ⧸ principalDivisors H_b T` with values in `Unit → New.QuotSpan ((ℓ : O) ^ B)`. -/
def brumerStarkRayClassDualMinus (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] (O : Type) [CommRing O] (b B : ℕ)
    (T : Set (FinPlace (layerField ℓ E b)))
    (hT_st : ∀ w, w ∈ T ↔ w.comap (twistAutLayerField b 1 true).toRingHom ∈ T) :
    Submodule O
      ((New.BrumerStark.divisorsOff (layerField ℓ E b) T ⧸
          New.BrumerStark.principalDivisors (layerField ℓ E b) T) →+
        (Unit → New.QuotSpan ((ℓ : O) ^ B))) where
  carrier := {χ | ∀ q, χ (brumerStarkRayClassAut (twistAutLayerField b 1 true) hT_st q) = -χ q}
  add_mem' {χ₁ χ₂} h₁ h₂ q := by simp only [AddMonoidHom.add_apply, h₁ q, h₂ q, neg_add]
  zero_mem' q := by simp
  smul_mem' c χ h q := by simp only [AddMonoidHom.smul_apply, h q, smul_neg]

/-- **Node D1 directly on `New.BrumerStark`'s ray class group (`RayClassDivisors` / `BurnsSequence`):**
canonical `O`-linear isomorphism between `New.OddPart.layerCharsMinus (inertiaAwayFrom_star 𝔮)`
and `brumerStarkRayClassDualMinus ℓ E O b B (layerPlacesAbove ℓ E b 𝔮)`. -/
def layerCharsMinus_inertiaAwayFrom_equiv_brumerStark {O : Type} [CommRing O] {b B : ℕ}
    {𝔮 : FinPlace (maximalRealSubfield E)}
    (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal) :
    New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
        (inertiaAwayFrom_star 𝔮) ≃ₗ[O]
      brumerStarkRayClassDualMinus ℓ E O b B (layerPlacesAbove ℓ E b 𝔮)
        (layerPlacesAbove_stable_twist b 1 true 𝔮) := by
  let T := layerPlacesAbove ℓ E b 𝔮
  let hT := finite_layerPlacesAbove (ℓ := ℓ) (E := E) b 𝔮
  let hT_st := layerPlacesAbove_stable_twist (ℓ := ℓ) (E := E) b 1 true 𝔮
  let e1 := layerCharsMinus_inertiaAwayFrom_equiv (O := O) (b := b) (B := B) h𝔮
  let e2 := ideleRayClassGroupEmptyEquivBrumerStark (H := layerField ℓ E b) hT
  let tr : rayClassDualMinus ℓ E O b B ∅ T (empty_stable_twist b 1 true) hT_st ≃ₗ[O]
      brumerStarkRayClassDualMinus ℓ E O b B T hT_st :=
    { toFun := fun ψ ↦ ⟨ψ.1.comp e2.symm.toAddMonoidHom, fun q ↦ by
        change ψ.1 (e2.symm (brumerStarkRayClassAut (twistAutLayerField b 1 true) hT_st q)) =
          -ψ.1 (e2.symm q)
        have heq := ideleRayClassGroupEmptyEquivBrumerStark_twistRayClassAut (ℓ := ℓ) (E := E)
          (b := b) 1 true hT hT_st (e2.symm q)
        have hsymm : e2.symm (brumerStarkRayClassAut (twistAutLayerField b 1 true) hT_st q) =
            (starRayClassAut b (empty_stable_twist b 1 true) hT_st).toAdditive (e2.symm q) := by
          apply e2.injective
          simpa [e2] using heq.symm
        rw [hsymm]
        exact ψ.2 (e2.symm q)⟩
      invFun := fun χ ↦ ⟨χ.1.comp e2.toAddMonoidHom, fun c ↦ by
        change χ.1 (e2 ((starRayClassAut b (empty_stable_twist b 1 true) hT_st).toAdditive c)) =
          -χ.1 (e2 c)
        rw [ideleRayClassGroupEmptyEquivBrumerStark_twistRayClassAut (ℓ := ℓ) (E := E)
          (b := b) 1 true hT hT_st c]
        exact χ.2 (e2 c)⟩
      left_inv := fun ψ ↦ Subtype.ext (AddMonoidHom.ext fun c ↦ by simp [e2])
      right_inv := fun χ ↦ Subtype.ext (AddMonoidHom.ext fun q ↦ by simp [e2])
      map_add' := fun _ _ ↦ Subtype.ext (AddMonoidHom.ext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (AddMonoidHom.ext fun _ ↦ rfl) }
  exact e1.trans tr

/-- **Node D1 ↔ M6 Galois equivariance:** `layerCharsMinus_inertiaAwayFrom_equiv_brumerStark`
intertwines `New.OddPart.layerMinusConj ... g` with precomposition by
`brumerStarkRayClassAut (twistAutLayerField b g⁻¹ false)` (matching `erh-28`'s `charAct`!). -/
theorem layerCharsMinus_inertiaAwayFrom_equiv_brumerStark_conj {O : Type} [CommRing O] {b B : ℕ}
    {𝔮 : FinPlace (maximalRealSubfield E)}
    (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)
    (g : Gal(New.Ω / E))
    (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
      (inertiaAwayFrom_star 𝔮))
    (q : New.BrumerStark.divisorsOff (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮) ⧸
      New.BrumerStark.principalDivisors (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮)) :
    (layerCharsMinus_inertiaAwayFrom_equiv_brumerStark (O := O) (B := B) h𝔮
        (New.OddPart.layerMinusConj (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮) g φ)).1 q =
      (layerCharsMinus_inertiaAwayFrom_equiv_brumerStark (O := O) (B := B) h𝔮 φ).1
        (brumerStarkRayClassAut (twistAutLayerField b g⁻¹ false)
          (layerPlacesAbove_stable_twist b g⁻¹ false 𝔮) q) := by
  let T := layerPlacesAbove ℓ E b 𝔮
  let hT := finite_layerPlacesAbove (ℓ := ℓ) (E := E) b 𝔮
  let e2 := ideleRayClassGroupEmptyEquivBrumerStark (H := layerField ℓ E b) hT
  have h1 := layerCharsMinus_inertiaAwayFrom_equiv_conj (O := O) (B := B) h𝔮 g φ (e2.symm q)
  have heq := ideleRayClassGroupEmptyEquivBrumerStark_twistRayClassAut (ℓ := ℓ) (E := E)
    (b := b) g⁻¹ false hT (layerPlacesAbove_stable_twist b g⁻¹ false 𝔮) (e2.symm q)
  have hsymm : e2.symm (brumerStarkRayClassAut (twistAutLayerField b g⁻¹ false)
      (layerPlacesAbove_stable_twist b g⁻¹ false 𝔮) q) =
      (galRayClassAut b g⁻¹ (empty_stable_twist b g⁻¹ false)
        (layerPlacesAbove_stable_twist b g⁻¹ false 𝔮)).toAdditive (e2.symm q) := by
    apply e2.injective
    simpa [e2] using heq.symm
  change (layerCharsMinus_inertiaAwayFrom_equiv (O := O) (b := b) (B := B) h𝔮
      (New.OddPart.layerMinusConj (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮) g φ)).1
      (e2.symm q) =
    (layerCharsMinus_inertiaAwayFrom_equiv (O := O) (b := b) (B := B) h𝔮 φ).1
      (e2.symm (brumerStarkRayClassAut (twistAutLayerField b g⁻¹ false)
        (layerPlacesAbove_stable_twist b g⁻¹ false 𝔮) q))
  rw [hsymm]
  exact h1

end BrumerStarkD1Equivariance

end New.OddPart
