import Lib.ClassField.Global.ExistenceTheorem
import New.Congruences.BrumerStark.LayerSmoothingIndex

/-!
# Brumer–Stark Node H5: Projected Minus-Part Ray Class Groups, Norm Surjectivity, and Ramification Cancellation

This file formalises the core number-theoretic engine behind the **projected odd-prime H5
divisibility** required by `ERH.DKRibet` (`CyclicLayerRibetIndex.ConeArithmetic.of_square.h5`,
Dasgupta–Kakde *Ann. of Math.* 197 (2023), §§5.1–5.2):

1. **Functoriality of idelic `T`-ray class groups (`Section 1`):**
   for any finite Galois extension `H / H'` of CM number fields and any `star`-stable finite set
   `T'` of finite places of `H'` with `T = {w : FinPlace H | w.below H' ∈ T'}`:
   * `New.BrumerStark.ideleRayExtend`: canonical extension homomorphism `Cl^{T'}(H') →* Cl^T(H)`.
   * `New.BrumerStark.ideleRayNorm`: canonical norm homomorphism `Cl^T(H) →* Cl^{T'}(H')`
     (via `finAdeleIncl_adeleNorm` + ultrametric principal-unit preservation, requiring ZERO
     unramifiedness hypothesis on `T'`).
   * `New.BrumerStark.ideleRayExtend_star`, `ideleRayNorm_star`,
     `ideleRayNorm_comp_extend` (`Nm ∘ j = (·) ^ [H : H']`), and
     `ideleRayExtend_comp_norm` (`j ∘ Nm = ∏ σ : Gal(H/H'), σ • ·`).

2. **Unconditional minus-part capitulation injectivity & abelian norm surjectivity (`Section 2`):**
   for EVERY odd prime `p ≠ 2`, EVERY finite Galois extension `H / H'` of CM fields, and EVERY
   `star`-stable finite `T'` such that `smoothIntUnits H T` is torsion-free:
   * `New.BrumerStark.ideleRayExtend_injective_on_minusPPart`:
     `j : Cl^{T'}(H')⁻_p ↪ Cl^T(H)⁻_p` is **INJECTIVE** (zero capitulation kernel on the
     smoothed minus part, because `smoothIntUnits H T ≤ realUnitsSubgroup H`).
   * `New.BrumerStark.ideleRayNorm_surjective_on_minusPPart`:
     when `H / (maximalRealSubfield H')` is abelian (in particular whenever `H / F` is abelian CM
     with `F ⊆ H' ⊆ H`), `Nm : Cl^T(H)⁻_p ↠ Cl^{T'}(H')⁻_p` is **SURJECTIVE** (proved via
     `adeleNorm H'⁺ H' (a / star a) = 1` + `artinMap_map_adeleNorm` + `abelianLift_artinMap_eq_one_iff`,
     even when `H / H'` is unramified or wildly ramified!).
   * `New.BrumerStark.card_minusPPart_quot_norm_eq_div`:
     `Nat.card (Cl^T(H)⁻_p ⧸ (j ∘ Nm).range) * Nat.card (Cl^{T'}(H')⁻_p) = Nat.card (Cl^T(H)⁻_p)`.

3. **Exact ramification-index lower bound on the divisor image modulo `j(Cl^{T'}(H'))` (`Section 3`):**
   for any finite `star`-stable set `S_H` of places of `H` disjoint from `T` such that every
   `w ∈ S_H` is fixed by `Gal(H / H')` (i.e. `Gal(H / H') ≤ D_w`):
   * `New.BrumerStark.ramificationIdx_dvd_of_divToIdeleRay_mem_extend`:
     if `n : S_H → ℤ` is anti-invariant (`n (star w) = -n w`) and `divToIdeleRay n ∈ (j).range`,
     then `((w.asIdeal.ramificationIdx (𝓞 H') : ℕ) : ℤ) ∣ 2 * n w` for every `w ∈ S_H`
     (and `e(w | w') ∣ n w` whenever `e(w | w')` is odd, in particular a `p`-power for odd `p`).
   * `New.BrumerStark.ramificationIdx_dvd_of_divToIdeleRay_mem_norm_minusPPart`:
     exact `p`-primary minus-part version modulo `(j ∘ Nm).range`, supplying the exact
     ramification cancellation `∏ e(w | w')^{r_v} ∣ #(Im(B_S → Cl^T(H)⁻_p / N_Δ))` needed to match
     `Nat.card (R ⊗[ℤ[G]] Nabla P)` against the nonzero-orbit smoothed Euler product!
-/

noncomputable section

open Finset IsDedekindDomain NumberField Subgroup QuotientGroup Units FiniteAdeleRing
open scoped Classical Pointwise NumberField NumberField.AdeleRing

namespace New.BrumerStark

/-! ## Section 1: Functorial extension and norm maps on idelic `T`-ray class groups -/

section FunctorialIdeleRay

variable (H' H : Type) [Field H'] [NumberField H'] [IsCMField H']
  [Field H] [NumberField H] [IsCMField H] [Algebra H' H]

/-- Lift a set of finite places of `H'` to all finite places of `H` lying above it. -/
def placesAboveSet (T' : Set (New.FinPlace H')) : Set (New.FinPlace H) :=
  {w : New.FinPlace H | w.below H' ∈ T'}

omit [NumberField H'] [IsCMField H'] [IsCMField H] in
lemma placesAboveSet_finite {T' : Set (New.FinPlace H')} (hT' : T'.Finite) :
    (placesAboveSet H' H T').Finite := by
  classical
  have hsub : placesAboveSet H' H T' ⊆ ⋃ v ∈ hT'.toFinset, {w : New.FinPlace H | w.below H' = v} := by
    intro w hw
    exact Set.mem_biUnion ((Set.Finite.mem_toFinset hT').2 hw) rfl
  refine (Set.Finite.biUnion (Finset.finite_toSet _) fun v _ ↦ ?_).subset hsub
  have hv_ne : v.asIdeal ≠ ⊥ := v.ne_bot
  have hmap_ne : Ideal.map (algebraMap (𝓞 H') (𝓞 H)) v.asIdeal ≠ ⊥ := by
    intro h0
    have h1 : v.asIdeal ≤ Ideal.comap (algebraMap (𝓞 H') (𝓞 H)) ⊥ := by
      rw [← h0]; exact Ideal.le_comap_map
    rw [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 H') (𝓞 H))] at h1
    exact hv_ne (le_bot_iff.1 h1)
  have hsub2 : {w : New.FinPlace H | w.below H' = v} ⊆
      (fun w : New.FinPlace H ↦ w.asIdeal) ⁻¹'
        ({I : Ideal (𝓞 H) | I ∈ UniqueFactorizationMonoid.normalizedFactors
          (Ideal.map (algebraMap (𝓞 H') (𝓞 H)) v.asIdeal)}) := by
    intro w hw
    have hw_le : Ideal.map (algebraMap (𝓞 H') (𝓞 H)) v.asIdeal ≤ w.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      exact (congrArg HeightOneSpectrum.asIdeal hw).ge
    exact (Ideal.mem_normalizedFactors_iff hmap_ne).2 ⟨w.isPrime, hw_le⟩
  exact Set.Finite.subset (Set.Finite.preimage (fun a _ b _ h ↦ HeightOneSpectrum.ext h)
    (Multiset.finite_toSet _)) hsub2

lemma below_star_cm (w : New.FinPlace H) :
    (star w).below H' = star (w.below H') := by
  apply HeightOneSpectrum.ext
  ext x
  change algebraMap (𝓞 H') (𝓞 H) x ∈ (star w).asIdeal ↔ star x ∈ (w.below H').asIdeal
  rw [New.mem_star_place]
  change star (algebraMap (𝓞 H') (𝓞 H) x) ∈ w.asIdeal ↔ algebraMap (𝓞 H') (𝓞 H) (star x) ∈ w.asIdeal
  have hstar : star (algebraMap (𝓞 H') (𝓞 H) x) = algebraMap (𝓞 H') (𝓞 H) (star x) := by
    apply Subtype.ext
    change ((star (algebraMap (𝓞 H') (𝓞 H) x) : 𝓞 H) : H) = algebraMap H' H ((star x : 𝓞 H') : H')
    rw [New.coe_star_ringOfIntegers, New.coe_star_ringOfIntegers]
    exact (New.map_star_CM (algebraMap H' H) (x : H')).symm
  rw [hstar]

lemma placesAboveSet_star {T' : Set (New.FinPlace H')}
    (hT'_star : ∀ v, v ∈ T' ↔ star v ∈ T') :
    ∀ w, w ∈ placesAboveSet H' H T' ↔ star w ∈ placesAboveSet H' H T' := by
  intro w
  change w.below H' ∈ T' ↔ (star w).below H' ∈ T'
  rw [below_star_cm H' H w]
  exact hT'_star (w.below H')

omit [IsCMField H'] [IsCMField H] in
lemma finAdeleIncl_mem_rayIdeleSubgroup (T' : Set (New.FinPlace H'))
    {a : (𝔸f H')ˣ} (ha : a ∈ New.rayIdeleSubgroup H' ∅ T') :
    a.map (New.finAdeleIncl H' H).toMonoidHom ∈
      New.rayIdeleSubgroup H ∅ (placesAboveSet H' H T') := by
  have hcomap := CMRay.comap_ray_level (algebraMap H' H) (∅ : Set (New.FinPlace H))
    (placesAboveSet H' H T')
  have hS : (New.FinPlace.comap (algebraMap H' H) '' (∅ : Set (New.FinPlace H))ᶜ)ᶜ = ∅ := by
    ext v
    simp only [Set.mem_compl_iff, Set.compl_empty, Set.image_univ, Set.mem_range,
      Set.mem_empty_iff_false, iff_false, not_not]
    exact New.FinPlace.comap_surjective (algebraMap H' H) v
  have hT : New.FinPlace.comap (algebraMap H' H) '' placesAboveSet H' H T' = T' := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hv
      obtain ⟨w, hw⟩ := New.FinPlace.comap_surjective (algebraMap H' H) v
      exact ⟨w, show w.below H' ∈ T' by change New.FinPlace.comap (algebraMap H' H) w ∈ T'; rwa [hw], hw⟩
  rw [hS, hT] at hcomap
  exact (SetLike.ext_iff.1 hcomap a).2 ha

omit [IsCMField H] in
private lemma valued_prod_sub_one_lt_one {w : New.FinPlace H} {ι : Type*}
    (s : Finset ι) (f : ι → New.LocField w) (hf : ∀ i ∈ s, Valued.v (f i - 1) < 1) :
    Valued.v ((∏ i ∈ s, f i) - 1) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa : Valued.v (f a - 1) < 1 := hf a (Finset.mem_insert_self a s)
    have hfs : Valued.v ((∏ i ∈ s, f i) - 1) < 1 :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa_le : Valued.v (f a) ≤ 1 := by
      have h1 : f a = (f a - 1) + 1 := by ring
      rw [h1]
      exact le_trans (Valuation.map_add _ _ _) (max_le hfa.le (by simp))
    have hsplit : f a * (∏ i ∈ s, f i) - 1 = f a * ((∏ i ∈ s, f i) - 1) + (f a - 1) := by ring
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hfa)
    rw [map_mul]
    calc Valued.v (f a) * Valued.v ((∏ i ∈ s, f i) - 1)
        ≤ 1 * Valued.v ((∏ i ∈ s, f i) - 1) := mul_le_mul_left hfa_le _
      _ < 1 := by simpa using hfs

private lemma comap_gal_below {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (σ : Gal(L / K)) (w : New.FinPlace L) :
    (w.comap (σ : L →+* L)).below K = w.below K := by
  apply HeightOneSpectrum.ext
  change Ideal.comap (algebraMap (𝓞 K) (𝓞 L))
      (Ideal.comap (RingOfIntegers.mapRingHom (σ : L →+* L)) w.asIdeal) =
    Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal
  rw [Ideal.comap_comap]
  have hcomp : (RingOfIntegers.mapRingHom (σ : L →+* L)).comp (algebraMap (𝓞 K) (𝓞 L)) =
      algebraMap (𝓞 K) (𝓞 L) := by
    ext x
    change σ (algebraMap K L (x : K)) = algebraMap K L (x : K)
    exact σ.commutes (x : K)
  rw [hcomp]

private lemma gal_smul_below {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (σ : Gal(L / K)) (w : New.FinPlace L) :
    (σ • w).below K = w.below K := by
  have hc : w.comap ((σ⁻¹ : Gal(L / K)) : L →+* L) = σ • w := by
    have h1 := GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul σ⁻¹ w
    rw [inv_inv] at h1
    exact h1
  rw [← hc]
  exact comap_gal_below σ⁻¹ w

omit [IsCMField H'] [IsCMField H] in
/-- For ANY finite Galois extension `H / H'` of number fields and ANY `T'`, the adelic norm maps
`rayIdeleSubgroup H ∅ (placesAboveSet H' H T')` into `rayIdeleSubgroup H' ∅ T'` (requiring ZERO
unramifiedness assumption on `T'`). -/
lemma adeleNorm_mem_rayIdeleSubgroup [IsGalois H' H] (T' : Set (New.FinPlace H'))
    {y : (𝔸f H)ˣ} (hy : y ∈ New.rayIdeleSubgroup H ∅ (placesAboveSet H' H T')) :
    y.map (New.adeleNorm H' H) ∈ New.rayIdeleSubgroup H' ∅ T' := by
  have hy_unit : y ∈ New.idelesUnitOff (K := H) ∅ := by
    rw [New.mem_idelesUnitOff]
    intro w _
    by_cases hw : w ∈ placesAboveSet H' H T'
    · exact New.valued_eq_one_of_sub_one_lt_one (hy.1 w hw)
    · exact hy.2 w (by simp [hw])
  refine ⟨fun v hv ↦ ?_, fun v _ ↦ New.v_adeleNorm_eq_one hy_unit v⟩
  obtain ⟨w, hw⟩ := New.FinPlace.comap_surjective (algebraMap H' H) v
  have hincl : (y.map (New.adeleNorm H' H)).map (New.finAdeleIncl H' H).toMonoidHom =
      ∏ σ : Gal(H/H'), y.map (New.adeleMap (σ : H →+* H)).toMonoidHom := by
    apply Units.ext
    change New.finAdeleIncl H' H (New.adeleNorm H' H y.val) =
      Units.coeHom (𝔸f H) (∏ σ : Gal(H/H'), y.map (New.adeleMap (σ : H →+* H)).toMonoidHom)
    rw [New.finAdeleIncl_adeleNorm, map_prod]
    rfl
  have hprod_lt : Valued.v (((y.map (New.adeleNorm H' H)).map (New.finAdeleIncl H' H).toMonoidHom).val w - 1) < 1 := by
    rw [hincl]
    have hval : (∏ σ : Gal(H/H'), y.map (New.adeleMap (σ : H →+* H)).toMonoidHom).val w =
        ∏ σ : Gal(H/H'), (New.adeleMap (σ : H →+* H) y.val) w := by
      change (Units.coeHom (New.LocField w)) (New.ideleAt w (∏ σ : Gal(H/H'), y.map (New.adeleMap (σ : H →+* H)).toMonoidHom)) = _
      rw [map_prod, map_prod]
      rfl
    rw [hval]
    refine valued_prod_sub_one_lt_one H Finset.univ _ fun σ _ ↦ ?_
    have hcomp : (w.comap (σ : H →+* H)).below H' = v := (comap_gal_below σ w).trans hw
    have hmem : w.comap (σ : H →+* H) ∈ placesAboveSet H' H T' := by
      change (w.comap (σ : H →+* H)).below H' ∈ T'
      rwa [hcomp]
    have happ := New.adeleMap_apply (σ : H →+* H) (w := w) rfl y.val
    rw [happ, ← map_one (New.locMap (σ : H →+* H) (w := w) rfl), ← map_sub,
      New.v_locMap_eq_of_surjective _ _ σ.surjective]
    exact hy.1 _ hmem
  have happ := New.adeleMap_apply (algebraMap H' H) (w := w) hw (New.adeleNorm H' H y.val)
  change Valued.v ((New.adeleMap (algebraMap H' H) (New.adeleNorm H' H y.val)) w - 1) < 1 at hprod_lt
  rw [happ, ← map_one (New.locMap (algebraMap H' H) (w := w) hw), ← map_sub] at hprod_lt
  exact (New.isEquiv_comap_locMap (algebraMap H' H) hw).lt_one_iff_lt_one.1 hprod_lt

/-- Canonical extension homomorphism `Cl^{T'}(H') →* Cl^T(H)` on idelic ray class groups. -/
def ideleRayExtend (T' : Set (New.FinPlace H')) :
    New.IdeleRayClassGroup H' ∅ T' →*
      New.IdeleRayClassGroup H ∅ (placesAboveSet H' H T') :=
  QuotientGroup.map (New.principalIdele.range ⊔ New.rayIdeleSubgroup H' ∅ T')
    (New.principalIdele.range ⊔ New.rayIdeleSubgroup H ∅ (placesAboveSet H' H T'))
    (Units.map (New.finAdeleIncl H' H).toMonoidHom) <| by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine Subgroup.mem_sup_left ⟨x.map (algebraMap H' H).toMonoidHom, ?_⟩
      apply Units.ext
      change ((algebraMap H' H (x : H')) : 𝔸f H) = New.finAdeleIncl H' H ((x : H') : 𝔸f H')
      exact (New.adeleMap_algebraMap (algebraMap H' H) (x : H')).symm
    · intro a ha
      exact Subgroup.mem_sup_right (finAdeleIncl_mem_rayIdeleSubgroup H' H T' ha)

omit [IsCMField H'] [IsCMField H] in
@[simp]
lemma ideleRayExtend_mk (T' : Set (New.FinPlace H')) (a : (𝔸f H')ˣ) :
    ideleRayExtend H' H T' (QuotientGroup.mk a) =
      QuotientGroup.mk (a.map (New.finAdeleIncl H' H).toMonoidHom) := rfl

/-- `ideleRayExtend` commutes with complex conjugation `starIdeleRayEquiv`. -/
lemma ideleRayExtend_star {T' : Set (New.FinPlace H')}
    (hT'_star : ∀ v, v ∈ T' ↔ star v ∈ T') (x : New.IdeleRayClassGroup H' ∅ T') :
    ideleRayExtend H' H T' (starIdeleRayEquiv H' T' hT'_star x) =
      starIdeleRayEquiv H (placesAboveSet H' H T') (placesAboveSet_star H' H hT'_star)
        (ideleRayExtend H' H T' x) := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [starIdeleRayEquiv_mk, ideleRayExtend_mk, ideleRayExtend_mk, starIdeleRayEquiv_mk]
    congr 1
    apply Units.ext
    exact New.adeleMap_star (algebraMap H' H) a.val

/-- Canonical norm homomorphism `Cl^T(H) →* Cl^{T'}(H')` on idelic ray class groups. -/
def ideleRayNorm [IsGalois H' H] (T' : Set (New.FinPlace H')) :
    New.IdeleRayClassGroup H ∅ (placesAboveSet H' H T') →*
      New.IdeleRayClassGroup H' ∅ T' :=
  QuotientGroup.map (New.principalIdele.range ⊔ New.rayIdeleSubgroup H ∅ (placesAboveSet H' H T'))
    (New.principalIdele.range ⊔ New.rayIdeleSubgroup H' ∅ T')
    (Units.map (New.adeleNorm H' H)) <| by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact Subgroup.mem_sup_left ⟨x.map (Algebra.norm H'), (New.map_adeleNorm_principalIdele x).symm⟩
    · intro y hy
      exact Subgroup.mem_sup_right (adeleNorm_mem_rayIdeleSubgroup H' H T' hy)

omit [IsCMField H'] [IsCMField H] in
@[simp]
lemma ideleRayNorm_mk [IsGalois H' H] (T' : Set (New.FinPlace H')) (y : (𝔸f H)ˣ) :
    ideleRayNorm H' H T' (QuotientGroup.mk y) =
      QuotientGroup.mk (y.map (New.adeleNorm H' H)) := rfl

/-- `ideleRayNorm` commutes with complex conjugation `starIdeleRayEquiv`. -/
lemma ideleRayNorm_star [IsGalois H' H] {T' : Set (New.FinPlace H')}
    (hT'_star : ∀ v, v ∈ T' ↔ star v ∈ T')
    (y : New.IdeleRayClassGroup H ∅ (placesAboveSet H' H T')) :
    ideleRayNorm H' H T' (starIdeleRayEquiv H (placesAboveSet H' H T')
        (placesAboveSet_star H' H hT'_star) y) =
      starIdeleRayEquiv H' T' hT'_star (ideleRayNorm H' H T' y) := by
  induction y using QuotientGroup.induction_on with
  | H a =>
    rw [starIdeleRayEquiv_mk, ideleRayNorm_mk, ideleRayNorm_mk, starIdeleRayEquiv_mk]
    congr 1
    exact New.units_map_adeleNorm_star a

omit [IsCMField H'] [IsCMField H] in
/-- `Nm ∘ j` raises every ray class in `Cl^{T'}(H')` to the `[H : H']`-th power. -/
lemma ideleRayNorm_comp_extend [IsGalois H' H] (T' : Set (New.FinPlace H'))
    (x : New.IdeleRayClassGroup H' ∅ T') :
    ideleRayNorm H' H T' (ideleRayExtend H' H T' x) = x ^ Module.finrank H' H := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [ideleRayExtend_mk, ideleRayNorm_mk, ← QuotientGroup.mk_pow]
    congr 1
    apply Units.ext
    change New.adeleNorm H' H (New.finAdeleIncl H' H a.val) = a.val ^ Module.finrank H' H
    exact New.adeleNorm_finAdeleIncl H' H a.val

/-- Galois action of `σ : Gal(H/H')` on `IdeleRayClassGroup H ∅ (placesAboveSet H' H T')`. -/
def galIdeleRayAut [IsGalois H' H] (T' : Set (New.FinPlace H')) (σ : Gal(H/H')) :
    New.IdeleRayClassGroup H ∅ (placesAboveSet H' H T') →*
      New.IdeleRayClassGroup H ∅ (placesAboveSet H' H T') :=
  QuotientGroup.map (New.principalIdele.range ⊔ New.rayIdeleSubgroup H ∅ (placesAboveSet H' H T'))
    (New.principalIdele.range ⊔ New.rayIdeleSubgroup H ∅ (placesAboveSet H' H T'))
    (Units.map (New.adeleMap (σ : H →+* H)).toMonoidHom) <| by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine Subgroup.mem_sup_left ⟨x.map (σ : H →+* H).toMonoidHom, ?_⟩
      apply Units.ext
      exact (New.adeleMap_algebraMap (σ : H →+* H) (x : H)).symm
    · intro y hy
      refine Subgroup.mem_sup_right ?_
      have hstab : ∀ (g : Gal(H/H')) w, w ∈ placesAboveSet H' H T' → g • w ∈ placesAboveSet H' H T' :=
        fun g w hw ↦ by change (g • w).below H' ∈ T'; rwa [gal_smul_below g w]
      exact CMRay.transport_mem_ray σ (fun _ h ↦ False.elim h) (hstab σ⁻¹) (hstab σ) hy

omit [IsCMField H'] [IsCMField H] in
@[simp]
lemma galIdeleRayAut_mk [IsGalois H' H] (T' : Set (New.FinPlace H')) (σ : Gal(H/H')) (y : (𝔸f H)ˣ) :
    galIdeleRayAut H' H T' σ (QuotientGroup.mk y) =
      QuotientGroup.mk (y.map (New.adeleMap (σ : H →+* H)).toMonoidHom) := rfl

omit [IsCMField H'] [IsCMField H] in
/-- `j ∘ Nm` equals the Galois norm operator `y ↦ ∏ σ : Gal(H/H'), σ • y`. -/
lemma ideleRayExtend_comp_norm [IsGalois H' H] (T' : Set (New.FinPlace H'))
    (y : New.IdeleRayClassGroup H ∅ (placesAboveSet H' H T')) :
    ideleRayExtend H' H T' (ideleRayNorm H' H T' y) =
      ∏ σ : Gal(H/H'), galIdeleRayAut H' H T' σ y := by
  induction y using QuotientGroup.induction_on with
  | H a =>
    rw [ideleRayNorm_mk, ideleRayExtend_mk]
    have hprod : (∏ σ : Gal(H/H'), galIdeleRayAut H' H T' σ (QuotientGroup.mk a)) =
        QuotientGroup.mk (∏ σ : Gal(H/H'), a.map (New.adeleMap (σ : H →+* H)).toMonoidHom) := by
      simp_rw [galIdeleRayAut_mk]
      exact (map_prod (QuotientGroup.mk'
        (New.principalIdele.range ⊔ New.rayIdeleSubgroup H ∅ (placesAboveSet H' H T'))) _ Finset.univ).symm
    rw [hprod]
    congr 1
    apply Units.ext
    change New.finAdeleIncl H' H (New.adeleNorm H' H a.val) =
      Units.coeHom (𝔸f H) (∏ σ : Gal(H/H'), a.map (New.adeleMap (σ : H →+* H)).toMonoidHom)
    rw [New.finAdeleIncl_adeleNorm, map_prod]
    rfl

end FunctorialIdeleRay

/-! ## Section 2: Unconditional minus-part capitulation injectivity & abelian norm surjectivity -/

section CapitulationAndNormSurjectivity

/-- **Unconditional minus-part capitulation injectivity (`j : Cl^{T'}(H')⁻_p ↪ Cl^T(H)⁻_p`):**
for EVERY finite Galois extension `H / H'` of CM number fields, EVERY odd prime `p ≠ 2`, and EVERY
`star`-stable finite `T'` such that `smoothIntUnits H (placesAboveSet H' H T')` is torsion-free,
`ideleRayExtend` is INJECTIVE on the `p`-primary minus part `minusPPart p`! -/
theorem ideleRayExtend_injective_on_minusPPart
    {H' H : Type} [Field H'] [NumberField H'] [IsCMField H']
    [Field H] [NumberField H] [IsCMField H] [Algebra H' H] [IsGalois H' H]
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {T' : Set (New.FinPlace H')} (hT'_star : ∀ v, v ∈ T' ↔ star v ∈ T')
    (hsmooth : ∀ u : (𝓞 H)ˣ, IsOfFinOrder u →
      u ∈ smoothIntUnits H (placesAboveSet H' H T') → u = 1) :
    Function.Injective
      ((ideleRayExtend H' H T').domRestrict
        (minusPPart p (starIdeleRayEquiv H' T' hT'_star))) := by
  let T := placesAboveSet H' H T'
  have hT_star : ∀ w, w ∈ T ↔ star w ∈ T := placesAboveSet_star H' H hT'_star
  have hreal : smoothIntUnits H T ≤ realUnitsSubgroup H :=
    smoothIntUnits_le_realUnitsSubgroup hT_star hsmooth
  rw [injective_iff_map_eq_one]
  intro ⟨x, hx_p, hx_minus⟩ hker
  apply Subtype.ext
  change x = 1
  -- Represent `x` by a finite idele `a : (𝔸f H')ˣ`.
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  change ideleRayExtend H' H T' (QuotientGroup.mk a) = 1 at hker
  rw [ideleRayExtend_mk, QuotientGroup.eq_one_iff] at hker
  obtain ⟨_, ⟨α, rfl⟩, u, hu, hαu⟩ := Subgroup.mem_sup.1 hker
  -- `principalIdele α * u = finAdeleIncl a` in `(𝔸f H)ˣ`.
  have hstab_T : ∀ (σ : Gal(H/H')) w, w ∈ T → σ • w ∈ T :=
    fun σ w hw ↦ by change (σ • w).below H' ∈ T'; rwa [gal_smul_below σ w]
  -- For every `σ : Gal(H/H')`, `σ α / α` lies in `smoothIntUnits H T`, hence is REAL!
  have hcocycle_real : ∀ σ : Gal(H/H'), star (σ (α : H) / (α : H)) = σ (α : H) / (α : H) := by
    intro σ
    have hσ_fix : (a.map (New.finAdeleIncl H' H).toMonoidHom).map
        (New.adeleMap (σ : H →+* H)).toMonoidHom =
        a.map (New.finAdeleIncl H' H).toMonoidHom := by
      apply Units.ext
      change New.adeleMap (σ : H →+* H) (New.adeleMap (algebraMap H' H) a.val) =
        New.adeleMap (algebraMap H' H) a.val
      rw [New.adeleMap_adeleMap]
      have hcomp : (σ : H →+* H).comp (algebraMap H' H) = algebraMap H' H :=
        RingHom.ext fun z ↦ σ.commutes z
      rw [hcomp]
    have hσ_eq : New.principalIdele (α.map (σ : H →+* H).toMonoidHom) *
        u.map (New.adeleMap (σ : H →+* H)).toMonoidHom =
        New.principalIdele α * u := by
      have h1 := congrArg (Units.map (New.adeleMap (σ : H →+* H)).toMonoidHom) hαu
      rw [map_mul, hσ_fix] at h1
      have hprin : (New.principalIdele α).map (New.adeleMap (σ : H →+* H)).toMonoidHom =
          New.principalIdele (α.map (σ : H →+* H).toMonoidHom) := by
        apply Units.ext
        exact New.adeleMap_algebraMap (σ : H →+* H) (α : H)
      rw [hprin] at h1
      exact h1.trans hαu.symm
    let cσ : Hˣ := α.map (σ : H →+* H).toMonoidHom * α⁻¹
    have hcσ_ray : New.principalIdele cσ ∈ New.rayIdeleSubgroup H ∅ T := by
      have hmul : New.principalIdele cσ = u * (u.map (New.adeleMap (σ : H →+* H)).toMonoidHom)⁻¹ := by
        rw [map_mul, map_inv]
        apply mul_right_cancel (b := New.principalIdele α * u.map (New.adeleMap (σ : H →+* H)).toMonoidHom)
        calc New.principalIdele (α.map (σ : H →+* H).toMonoidHom) * (New.principalIdele α)⁻¹ *
              (New.principalIdele α * u.map (New.adeleMap (σ : H →+* H)).toMonoidHom)
            = New.principalIdele (α.map (σ : H →+* H).toMonoidHom) *
                u.map (New.adeleMap (σ : H →+* H)).toMonoidHom := by group
          _ = New.principalIdele α * u := hσ_eq
          _ = u * (u.map (New.adeleMap (σ : H →+* H)).toMonoidHom)⁻¹ *
                (New.principalIdele α * u.map (New.adeleMap (σ : H →+* H)).toMonoidHom) := by
              ac_nf; simp [mul_assoc, mul_comm]
      rw [hmul]
      exact (New.rayIdeleSubgroup H ∅ T).mul_mem hu
        ((New.rayIdeleSubgroup H ∅ T).inv_mem
          (CMRay.transport_mem_ray σ (fun _ h ↦ False.elim h) (hstab_T σ⁻¹) (hstab_T σ) hu))
    have hcσ_unit : New.principalIdele cσ ∈ New.idelesUnitOff (K := H) ∅ := by
      rw [New.mem_idelesUnitOff]
      intro w _
      by_cases hw : w ∈ T
      · exact New.valued_eq_one_of_sub_one_lt_one (hcσ_ray.1 w hw)
      · exact hcσ_ray.2 w (by simp [hw])
    obtain ⟨uσ, huσ⟩ := (principalIdele_mem_idelesUnitOff_empty_iff).1 hcσ_unit
    have huσ_mem : uσ ∈ smoothIntUnits H T := by
      intro w hw
      have hlt : Valued.v (((New.principalIdele cσ).val w : New.LocField w) - 1) < 1 :=
        hcσ_ray.1 w hw
      have hcoe : ((cσ : H) : H) = ((uσ : 𝓞 H) : H) := congrArg Units.val huσ
      have hv_lt : w.intValuation ((uσ : 𝓞 H) - 1) < 1 := by
        rw [← HeightOneSpectrum.valuation_of_algebraMap (R := 𝓞 H) (K := H),
          ← New.v_algebraMap_eq_valuation (w := w)]
        have hsub_coe : (((uσ : 𝓞 H) - 1 : 𝓞 H) : H) = (cσ : H) - 1 := by
          change ((uσ : 𝓞 H) : H) - 1 = (cσ : H) - 1
          rw [hcoe]
        change Valued.v (algebraMap H (New.LocField w) (((uσ : 𝓞 H) - 1 : 𝓞 H) : H)) < 1
        rw [hsub_coe, map_sub, map_one]
        exact hlt
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem w _).1 hv_lt
    have huσ_real : uσ ∈ realUnitsSubgroup H := hreal huσ_mem
    obtain ⟨vσ, hvσ⟩ := huσ_real
    have hval_eq : σ (α : H) / (α : H) = ((uσ : 𝓞 H) : H) := by
      have h1 : (cσ : H) = σ (α : H) / (α : H) := by
        simp [cσ, div_eq_mul_inv]
      exact h1.symm.trans (congrArg Units.val huσ)
    rw [hval_eq, ← hvσ]
    have hcoe_v : (((Units.map (algebraMap (𝓞 (maximalRealSubfield H)) (𝓞 H)).toMonoidHom vσ : (𝓞 H)ˣ) : 𝓞 H) : H) =
        ((vσ : 𝓞 (maximalRealSubfield H)) : maximalRealSubfield H) := rfl
    rw [hcoe_v]
    exact IsCMField.complexConj_eq_self_iff H _ |>.2
      ((vσ : 𝓞 (maximalRealSubfield H)) : maximalRealSubfield H).2
  -- Therefore `β = α / star α` is fixed by EVERY `σ : Gal(H/H')`, hence lies in `(H')ˣ`!
  let β : Hˣ := α * (star α)⁻¹
  have hβ_fix : ∀ σ : Gal(H/H'), σ (β : H) = (β : H) := by
    intro σ
    have h1 : σ (β : H) / (β : H) = (σ (α : H) / (α : H)) / star (σ (α : H) / (α : H)) := by
      have hβval : (β : H) = (α : H) / star (α : H) := by
        change (α : H) * (((star α)⁻¹ : Hˣ) : H) = (α : H) / star (α : H)
        rw [div_eq_mul_inv, Units.val_inv_eq_inv_val]
        rfl
      have hσ_star : σ (star (α : H)) = star (σ (α : H)) := New.map_star_CM (σ : H →+* H) (α : H)
      rw [hβval, map_div₀, hσ_star, star_div₀]
      field_simp [α.ne_zero, (star α).ne_zero, map_ne_zero_iff (σ : H →+* H) σ.injective |>.2 α.ne_zero]
    rw [hcocycle_real σ, div_self (div_ne_zero (σ.injective.ne α.ne_zero |> fun _ ↦ by simp) α.ne_zero)] at h1
    exact (div_eq_one_iff_eq β.ne_zero).1 h1
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : H', algebraMap H' H β₀ = (β : H) := by
    have hmem : (β : H) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(H/H')) :=
      fun ⟨σ, _⟩ ↦ hβ_fix σ
    rw [IsGalois.fixedField_top] at hmem
    exact hmem
  have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ β.ne_zero (by rw [← hβ₀, h0, map_zero])
  let β₀u : H'ˣ := Units.mk0 β₀ hβ₀_ne
  -- Now `finAdeleIncl ((principalIdele β₀u)⁻¹ * (a * (star a)⁻¹)) = u * (star u)⁻¹ ∈ rayIdeleSubgroup H ∅ T`,
  -- so `(principalIdele β₀u)⁻¹ * (a * (star a)⁻¹) ∈ rayIdeleSubgroup H' ∅ T'`!
  have hquot_mem : (New.principalIdele β₀u)⁻¹ * (a * (star a)⁻¹) ∈ New.rayIdeleSubgroup H' ∅ T' := by
    have hcomap := CMRay.comap_ray_level (algebraMap H' H) (∅ : Set (New.FinPlace H)) T
    have hS : (New.FinPlace.comap (algebraMap H' H) '' (∅ : Set (New.FinPlace H))ᶜ)ᶜ = ∅ := by
      ext v
      simp only [Set.mem_compl_iff, Set.compl_empty, Set.image_univ, Set.mem_range,
        Set.mem_empty_iff_false, iff_false, not_not]
      exact New.FinPlace.comap_surjective (algebraMap H' H) v
    have hT : New.FinPlace.comap (algebraMap H' H) '' T = T' := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hv
        obtain ⟨w, hw⟩ := New.FinPlace.comap_surjective (algebraMap H' H) v
        exact ⟨w, by show w.below H' ∈ T'; change New.FinPlace.comap (algebraMap H' H) w ∈ T'; rw [hw]; exact hv, hw⟩
    rw [hS, hT] at hcomap
    rw [← (SetLike.ext_iff.1 hcomap _)]
    have hmap_eq : ((New.principalIdele β₀u)⁻¹ * (a * (star a)⁻¹)).map (New.finAdeleIncl H' H).toMonoidHom =
        u * (star u)⁻¹ := by
      have hprinβ : (New.principalIdele β₀u).map (New.finAdeleIncl H' H).toMonoidHom = New.principalIdele β := by
        apply Units.ext
        change New.adeleMap (algebraMap H' H) ((β₀ : H') : 𝔸f H') = ((β : H) : 𝔸f H)
        rw [New.adeleMap_algebraMap, hβ₀]
      have hstar_a : (star a).map (New.finAdeleIncl H' H).toMonoidHom =
          star (a.map (New.finAdeleIncl H' H).toMonoidHom) :=
        Units.ext (New.adeleMap_star (algebraMap H' H) a.val)
      have hstar_αu : New.principalIdele (star α) * star u =
          star (a.map (New.finAdeleIncl H' H).toMonoidHom) := by
        have h1 := congrArg star hαu
        rw [star_mul, mul_comm] at h1
        have hsp : star (New.principalIdele α) = New.principalIdele (star α) := by
          apply Units.ext; change star ((α : H) : 𝔸f H) = ((star α : Hˣ) : H); simp
        rwa [hsp] at h1
      rw [map_mul, map_inv, map_mul, map_inv, hprinβ, hstar_a, ← hstar_αu, ← hαu]
      change (New.principalIdele (α * (star α)⁻¹))⁻¹ * ((New.principalIdele α * u) *
        (New.principalIdele (star α) * star u)⁻¹) = u * (star u)⁻¹
      rw [map_mul, map_inv]
      simp only [mul_inv_rev, inv_inv]
      calc (New.principalIdele (star α) * (New.principalIdele α)⁻¹) *
            (New.principalIdele α * u * ((star u)⁻¹ * (New.principalIdele (star α))⁻¹))
          = (New.principalIdele (star α) * (New.principalIdele (star α))⁻¹) *
              ((New.principalIdele α)⁻¹ * New.principalIdele α) * (u * (star u)⁻¹) := by ac_rfl
        _ = u * (star u)⁻¹ := by rw [mul_inv_cancel, inv_mul_cancel, one_mul, one_mul]
    change ((New.principalIdele β₀u)⁻¹ * (a * (star a)⁻¹)).map (New.finAdeleIncl H' H).toMonoidHom ∈
      New.rayIdeleSubgroup H ∅ T
    rw [hmap_eq]
    have hstar_u : star u ∈ New.rayIdeleSubgroup H ∅ T := by
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
      · have h1 := hu.1 (star w) ((hT_star w).1 hw)
        have h2 := New.v_star_apply (x := u.val - 1) (w := w)
        change Valued.v ((star u).val w - 1) < 1
        have heq : (star u).val w - 1 = (star (u.val - 1)) w := by
          rw [star_sub, star_one]; rfl
        rw [heq, h2]; exact h1
      · have hw' : star w ∉ (∅ : Set (New.FinPlace H)) ∪ T := by
          intro hm; exact hw (hm.elim False.elim fun h ↦ Or.inr ((hT_star w).2 h))
        have h1 := hu.2 (star w) hw'
        have h2 := New.v_star_apply (x := u.val) (w := w)
        change Valued.v ((star u.val) w) = 1
        rwa [h2]
    exact (New.rayIdeleSubgroup H ∅ T).mul_mem hu ((New.rayIdeleSubgroup H ∅ T).inv_mem hstar_u)
  -- Therefore `a * (star a)⁻¹` is trivial in `IdeleRayClassGroup H' ∅ T'`, i.e., `mk a ^ 2 = 1`!
  have hsq : (QuotientGroup.mk (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup H' ∅ T') a) ^ 2 = 1 := by
    have h1 : QuotientGroup.mk (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup H' ∅ T') (a * (star a)⁻¹) = 1 := by
      rw [QuotientGroup.eq_one_iff]
      have hmul : a * (star a)⁻¹ = New.principalIdele β₀u * ((New.principalIdele β₀u)⁻¹ * (a * (star a)⁻¹)) := by
        group
      rw [hmul]
      exact Subgroup.mul_mem_sup ⟨β₀u, rfl⟩ hquot_mem
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    change QuotientGroup.mk a * (starIdeleRayEquiv H' T' hT'_star (QuotientGroup.mk a))⁻¹ = 1 at h1
    rw [hx_minus, inv_inv, ← pow_two] at h1
    exact h1
  -- Since `mk a` has `p`-power order and `p ≠ 2`, `(mk a)^2 = 1` implies `mk a = 1`!
  obtain ⟨k, hk⟩ := hx_p
  have hcop : Nat.Coprime 2 (p ^ k) :=
    ((Nat.prime_two.coprime_iff_not_dvd).2 fun hdvd ↦
      hp (((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).1 hdvd).symm)).pow_right k
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hcop
    (orderOf_dvd_of_pow_eq_one hsq) (orderOf_dvd_of_pow_eq_one hk))

/-- Helper: for any finite abelian extension `H / H'` with `H / H'⁺` abelian, and any cyclic
quotient character `χ` cutting out `H / H'`, `χ` kills `artinMap (a * (star a)⁻¹)` for EVERY
finite idele `a : (𝔸f H')ˣ`. -/
private lemma abelianLift_artinMap_div_star_eq_one
    {H' H : Type} [Field H'] [EmbeddedNumberField H'] [IsCMField H']
    [Field H] [EmbeddedNumberField H] [IsCMField H]
    [Algebra H' H] [IsScalarTower H' H New.Ω] [IsGalois H' H]
    [IsGalois (maximalRealSubfield H') H]
    [IsMulCommutative Gal(H / maximalRealSubfield H')]
    (χ : New.QZChar Gal(New.Ω / H')) [New.IsProGalois (New.QZChar.ker χ) H New.Ω]
    (a : (𝔸f H')ˣ) :
    New.QZChar.abelianLift χ (New.artinMap Gal(New.Ω / H') (a * (star a)⁻¹)) = 1 := by
  let F := maximalRealSubfield H'
  have : IsScalarTower F H' New.Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F H New.Ω := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap H' New.Ω (x : H') = algebraMap H New.Ω (algebraMap H' H (x : H'))
    exact IsScalarTower.algebraMap_apply H' H New.Ω (x : H')
  -- Step 1: Factor `χ` through `Gal(H / H') ≤ Gal(H / F)` and extend to `Gal(H / F)` (finite abelian!).
  obtain ⟨resH, hresH⟩ : ∃ φ : Gal(New.Ω / H') →ₜ* Gal(H / H'),
      ∀ (g : Gal(New.Ω / H')) (x : H), algebraMap H New.Ω (φ g • x) = g • algebraMap H New.Ω x :=
    New.exists_galois_restrict _ _ (algebraMap H New.Ω) (by simp [← IsScalarTower.algebraMap_apply])
  have hresH_ker : resH.toMonoidHom.ker = New.QZChar.ker χ := by
    have hfix := (New.eq_fixingSubgroup_of_isProGalois (K := H') (L := H) (V := New.QZChar.ker χ)).1
    rw [hfix]
    ext g
    change resH g = 1 ↔ ∀ y : Set.range (algebraMap H New.Ω), g • y.1 = y.1
    rw [AlgEquiv.ext_iff]
    constructor
    · rintro h ⟨_, x, rfl⟩
      rw [← hresH, AlgEquiv.smul_def, h x, AlgEquiv.one_apply]
    · intro h x
      apply (algebraMap H New.Ω).injective
      change algebraMap H New.Ω (resH g • x) = algebraMap H New.Ω x
      rw [hresH]
      exact h ⟨algebraMap H New.Ω x, x, rfl⟩
  have hresH_surj : Function.Surjective resH := by
    intro σ
    let g : Gal(New.Ω / H') := σ.liftNormal New.Ω
    refine ⟨g, AlgEquiv.ext fun x ↦ (algebraMap H New.Ω).injective ?_⟩
    change algebraMap H New.Ω (resH g • x) = algebraMap H New.Ω (σ x)
    rw [hresH]
    exact AlgEquiv.liftNormal_commutes σ New.Ω x
  -- Push `χ` down to `ψ₀ : Gal(H / H') →* Multiplicative QZ`.
  let ψ₀ : Gal(H / H') →* Multiplicative New.QZ :=
    (QuotientGroup.lift resH.toMonoidHom.ker (New.QZChar.toHom χ) fun g hg ↦ by
      rw [hresH_ker] at hg
      have h0 : χ.val g = 0 := hg
      change Multiplicative.ofAdd (χ.val g) = 1
      rw [h0, ofAdd_zero]).comp
      (QuotientGroup.quotientKerEquivOfSurjective resH.toMonoidHom hresH_surj).symm.toMonoidHom
  have hψ₀_comp (g : Gal(New.Ω / H')) : ψ₀ (resH g) = New.QZChar.toHom χ g := by
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective resH.toMonoidHom hresH_surj).symm (resH g) =
        QuotientGroup.mk g :=
      (QuotientGroup.quotientKerEquivOfSurjective resH.toMonoidHom hresH_surj).injective
        (by rw [MulEquiv.apply_symm_apply]; rfl)
    dsimp only [ψ₀]
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h1]
    rfl
  -- Embed `Gal(H / H') →* Gal(H / F)` (injective) and extend `ψ₀` to `ψF : Gal(H / F) →* Multiplicative QZ`.
  let inclGal : Gal(H / H') →* Gal(H / F) :=
    { toFun := fun σ ↦ { σ.toRingEquiv with commutes' := fun x ↦ σ.commutes (x : H') }
      map_one' := AlgEquiv.ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }
  have hincl_inj : Function.Injective inclGal := fun σ₁ σ₂ h ↦
    AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun h x
  let _ : CommGroup Gal(H / F) :=
    { (inferInstance : Group Gal(H / F)) with mul_comm := IsMulCommutative.is_comm.comm }
  let _ : CommGroup Gal(H / H') :=
    { (inferInstance : Group Gal(H / H')) with
      mul_comm := fun σ τ ↦ hincl_inj (by rw [map_mul, map_mul, mul_comm]) }
  obtain ⟨ψF_add, hψF_add⟩ :=
    New.QZ.exists_extend (W := New.QZ) inclGal.toAdditive ψ₀.toAdditive
      (by intro σ hσ
          have hσ1 : inclGal (Additive.toMul σ) = 1 := hσ
          have h1 : Additive.toMul σ = 1 := hincl_inj (hσ1.trans (map_one inclGal).symm)
          have h0 : σ = 0 := Additive.toMul.injective h1
          subst h0; exact map_zero _)
  let ψF : Gal(H / F) →* Multiplicative New.QZ := ψF_add.toMultiplicative
  have hψF_incl (σ : Gal(H / H')) : ψF (inclGal σ) = ψ₀ σ :=
    congrArg Multiplicative.ofAdd (hψF_add (Additive.ofMul σ))
  -- Pull `ψF` back along `resF : Gal(Ω / F) →ₜ* Gal(H / F)` to a continuous `QZChar Gal(Ω / F)`.
  obtain ⟨resF, hresF⟩ : ∃ φ : Gal(New.Ω / F) →ₜ* Gal(H / F),
      ∀ (g : Gal(New.Ω / F)) (x : H), algebraMap H New.Ω (φ g • x) = g • algebraMap H New.Ω x :=
    New.exists_galois_restrict _ _ (algebraMap H New.Ω) (by simp [← IsScalarTower.algebraMap_apply])
  have hψF_cont : Continuous (fun g : Gal(New.Ω / F) ↦ Multiplicative.toAdd (ψF (resF g))) :=
    (continuous_of_discreteTopology (f := fun σ : Gal(H / F) ↦ Multiplicative.toAdd (ψF σ))).comp resF.continuous
  let χF : New.QZChar Gal(New.Ω / F) :=
    ⟨fun g ↦ Multiplicative.toAdd (ψF (resF g)), hψF_cont,
     fun g₁ g₂ ↦ by
       change Multiplicative.toAdd (ψF (resF (g₁ * g₂))) =
         Multiplicative.toAdd (ψF (resF g₁)) + Multiplicative.toAdd (ψF (resF g₂))
       rw [map_mul, map_mul, toAdd_mul]⟩
  -- Use `exists_galois_restrict` for the canonical continuous inclusion `Gal(Ω/H') →ₜ* Gal(Ω/F)`.
  obtain ⟨φGal, hφGal⟩ : ∃ φ : Gal(New.Ω / H') →ₜ* Gal(New.Ω / F),
      ∀ (g : Gal(New.Ω / H')) (z : New.Ω), (RingHom.id New.Ω) (φ g • z) = g • (RingHom.id New.Ω) z :=
    New.exists_galois_restrict Gal(New.Ω / F) Gal(New.Ω / H') (RingHom.id New.Ω) fun g x ↦ by
      change g (algebraMap H' New.Ω (x : H')) = algebraMap H' New.Ω (x : H')
      exact g.commutes (x : H')
  have hχ_eq : χ = New.QZChar.comap φGal χF := by
    ext g
    have hres_eq : resF (φGal g) = inclGal (resH g) := by
      apply AlgEquiv.ext; intro x
      apply (algebraMap H New.Ω).injective
      change algebraMap H New.Ω (resF (φGal g) • x) = algebraMap H New.Ω (resH g • x)
      rw [hresF, hresH]
      exact hφGal g (algebraMap H New.Ω x)
    have hval : (New.QZChar.comap φGal χF).val g = Multiplicative.toAdd (ψF (resF (φGal g))) := rfl
    rw [hval, hres_eq, hψF_incl, hψ₀_comp]
    rfl
  -- Step 2: Apply `artinMap_map_adeleNorm` to `y = a * (star a)⁻¹`, whose norm to `F = H'⁺` is `1`!
  obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective (New.artinMap Gal(New.Ω / H') (a * (star a)⁻¹))
  have hnorm_one : (a * (star a)⁻¹).map (New.adeleNorm F H') = 1 := by
    apply Units.ext
    apply New.adeleMap_injective (algebraMap F H')
    change New.finAdeleIncl F H' (New.adeleNorm F H' (a * (star a)⁻¹).val) =
      New.adeleMap (algebraMap F H') (1 : 𝔸f F)
    rw [map_one, New.Cohomology.finAdeleIncl_adeleNorm_eq_mul_star]
    have hinv_star : star (a * (star a)⁻¹).val = ((a * (star a)⁻¹)⁻¹).val := by
      have h1 : star (a * (star a)⁻¹) = (a * (star a)⁻¹)⁻¹ := by
        rw [star_mul, star_inv, star_star, mul_inv_rev, inv_inv, mul_comm]
      exact congrArg Units.val h1
    rw [hinv_star]
    change ((a * (star a)⁻¹) * (a * (star a)⁻¹)⁻¹).val = 1
    rw [mul_inv_cancel, Units.val_one]
  have hartin_norm := New.artinMap_map_adeleNorm (Γ := Gal(New.Ω / F)) (Γ' := Gal(New.Ω / H'))
    (K := F) (L := H') (y := a * (star a)⁻¹) (g := φGal g') (g' := g')
    hg'.symm (RingHom.id New.Ω) (fun _ ↦ rfl) (fun z ↦ hφGal g' z)
  rw [hnorm_one, map_one] at hartin_norm
  -- Therefore `abelianLift χ (artinMap (a * (star a)⁻¹)) = abelianLift χF 1 = 1`!
  rw [← hg', hχ_eq]
  change New.QZChar.abelianLift (New.QZChar.comap φGal χF) (QuotientGroup.mk g') = 1
  rw [New.QZChar.abelianLift_mk]
  change New.QZChar.toHom χF (φGal g') = 1
  have h1 : New.QZChar.abelianLift χF (QuotientGroup.mk (φGal g')) = New.QZChar.toHom χF (φGal g') :=
    New.QZChar.abelianLift_mk χF (φGal g')
  rw [← h1, ← hartin_norm, map_one]

/-- Base case (cyclic `H / H'`): `ideleRayNorm` is surjective on `minusPPart p` for any odd `p ≠ 2`. -/
private lemma ideleRayNorm_surjective_on_minusPPart_of_isCyclic
    {H' H : Type} [Field H'] [NumberField H'] [IsCMField H']
    [Field H] [NumberField H] [IsCMField H] [Algebra H' H] [IsGalois H' H]
    [IsGalois (maximalRealSubfield H') H]
    [IsMulCommutative Gal(H / maximalRealSubfield H')]
    (hcyc : IsCyclic Gal(H / H'))
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {T' : Set (New.FinPlace H')} (hT' : T'.Finite) (hT'_star : ∀ v, v ∈ T' ↔ star v ∈ T') :
    Function.Surjective
      (((ideleRayNorm H' H T').domRestrict
        (minusPPart p (starIdeleRayEquiv H (placesAboveSet H' H T')
          (placesAboveSet_star H' H hT'_star)))).codRestrict
        (minusPPart p (starIdeleRayEquiv H' T' hT'_star)) fun y ↦ by
          refine ⟨?_, ?_⟩
          · obtain ⟨k, hk⟩ := y.2.1
            exact ⟨k, by change (ideleRayNorm H' H T' y.1) ^ p ^ k = 1; rw [← map_pow, hk, map_one]⟩
          · change starIdeleRayEquiv H' T' hT'_star (ideleRayNorm H' H T' y.1) = (ideleRayNorm H' H T' y.1)⁻¹
            rw [← ideleRayNorm_star H' H hT'_star y.1, y.2.2, map_inv]) := by
  let T := placesAboveSet H' H T'
  have hT_fin : T.Finite := placesAboveSet_finite H' H hT'
  have hT_star : ∀ w, w ∈ T ↔ star w ∈ T := placesAboveSet_star H' H hT'_star
  have _ : Finite (New.IdeleRayClassGroup H ∅ T) := New.finite_ideleRayClassGroup hT_fin
  -- Embed `H` (and hence `H'` and `H'⁺`) into `New.Ω`.
  let embH : H →+* New.Ω := New.Ω.fieldEmb H
  let _ : Algebra H New.Ω := embH.toAlgebra
  let _ : Algebra H' New.Ω := (embH.comp (algebraMap H' H)).toAlgebra
  have _ : IsScalarTower H' H New.Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨χ, hχ⟩ := New.exists_isProGalois_ker_of_isCyclic (K := H') (L := H) hcyc
  intro ⟨x, hx_p, hx_minus⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  -- By `abelianLift_artinMap_div_star_eq_one` + `abelianLift_artinMap_eq_one_iff`:
  -- `a * (star a)⁻¹ = principalIdele α * adeleNorm y`.
  have hkill := abelianLift_artinMap_div_star_eq_one χ a
  obtain ⟨α, y, -, hαy⟩ := (New.abelianLift_artinMap_eq_one_iff χ (a * (star a)⁻¹)).1 hkill
  -- In `Cl^{T'}(H')`, `mk a ^ 2 = ideleRayNorm (mk y)`.
  have hsq_eq : ideleRayNorm H' H T' (QuotientGroup.mk y) =
      (QuotientGroup.mk (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup H' ∅ T') a) ^ 2 := by
    rw [ideleRayNorm_mk]
    have h1 : QuotientGroup.mk (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup H' ∅ T')
        (a * (star a)⁻¹) =
        QuotientGroup.mk (New.principalIdele α * y.map (New.adeleNorm H' H)) :=
      congrArg QuotientGroup.mk hαy
    have hα1 : QuotientGroup.mk (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup H' ∅ T')
        (New.principalIdele α) = 1 :=
      (QuotientGroup.eq_one_iff (New.principalIdele α)).2 (Subgroup.mem_sup_left ⟨α, rfl⟩)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, hα1, one_mul] at h1
    change QuotientGroup.mk a * (starIdeleRayEquiv H' T' hT'_star (QuotientGroup.mk a))⁻¹ = _ at h1
    rw [hx_minus, inv_inv, ← pow_two] at h1
    exact h1.symm
  -- Project `mk y` onto `minusPPart p (Cl^T(H))`:
  let N := Nat.card (New.IdeleRayClassGroup H ∅ T)
  let e := N.factorization p
  let m := N / p ^ e
  have hNm : p ^ e * m = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hm_cop : Nat.Coprime p m := Nat.coprime_ordCompl Fact.out Nat.card_pos.ne'
  let cy := starIdeleRayEquiv H T hT_star
  let y0 : New.IdeleRayClassGroup H ∅ T := QuotientGroup.mk y
  let z0 : New.IdeleRayClassGroup H ∅ T := (y0 * (cy y0)⁻¹) ^ m
  have hz0_mem : z0 ∈ minusPPart p cy := by
    refine ⟨⟨e, ?_⟩, ?_⟩
    · change ((y0 * (cy y0)⁻¹) ^ m) ^ p ^ e = 1
      rw [← pow_mul, mul_comm m (p ^ e), hNm]
      let _ : Fintype (New.IdeleRayClassGroup H ∅ T) := Fintype.ofFinite _
      change (y0 * (cy y0)⁻¹) ^ Nat.card (New.IdeleRayClassGroup H ∅ T) = 1
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    · change cy ((y0 * (cy y0)⁻¹) ^ m) = ((y0 * (cy y0)⁻¹) ^ m)⁻¹
      rw [map_pow, map_mul, map_inv, starIdeleRayEquiv_involutive hT_star,
        ← inv_pow, mul_inv_rev, inv_inv, mul_comm]
  have hz0_map : ideleRayNorm H' H T' z0 =
      (QuotientGroup.mk (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup H' ∅ T') a) ^ (4 * m) := by
    change ideleRayNorm H' H T' ((y0 * (cy y0)⁻¹) ^ m) = _
    rw [map_pow, map_mul, map_inv, ideleRayNorm_star H' H hT'_star, hsq_eq,
      map_pow, hx_minus, inv_pow, inv_inv, ← pow_add, ← pow_mul]
  obtain ⟨k, hk⟩ := hx_p
  have h2_cop : Nat.Coprime 2 p :=
    (Nat.prime_two.coprime_iff_not_dvd).2 fun hdvd ↦
      hp (((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).1 hdvd).symm)
  have h4m_cop : Nat.Coprime (4 * m) (p ^ k) :=
    ((show Nat.Coprime 4 p from by simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2_cop.pow_left 2).mul_left
      hm_cop.symm).pow_right k
  -- Pick `r : ℕ` with `4 * m * r ≡ 1 [MOD p ^ k]`.
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (4 * m * r) % p ^ k = 1 % p ^ k := by
    have _ : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
    obtain ⟨u, hu⟩ := ((ZMod.isUnit_iff_coprime (4 * m) (p ^ k)).2 h4m_cop).exists_right_inv
    refine ⟨u.val, ?_⟩
    have h1 : (((4 * m * u.val : ℕ) : ZMod (p ^ k))) = (1 : ZMod (p ^ k)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hu]
    exact (ZMod.natCast_eq_natCast_iff' (4 * m * u.val) 1 (p ^ k)).1 (by simpa using h1)
  refine ⟨⟨z0 ^ r, (minusPPart p cy).pow_mem hz0_mem r⟩, Subtype.ext ?_⟩
  change ideleRayNorm H' H T' (z0 ^ r) = QuotientGroup.mk a
  rw [map_pow, hz0_map, ← pow_mul]
  have hdiv : ∃ q : ℕ, 4 * m * r = q * p ^ k + (4 * m * r) % p ^ k :=
    ⟨4 * m * r / p ^ k, by rw [mul_comm (4 * m * r / p ^ k) (p ^ k), Nat.div_add_mod]⟩
  obtain ⟨q, hq⟩ := hdiv
  by_cases hpk1 : p ^ k = 1
  · rw [hpk1, pow_one] at hk
    rw [hk, one_pow]
  · have hmod1 : (4 * m * r) % p ^ k = 1 := by
      rw [hr, Nat.mod_eq_of_lt (lt_of_le_of_ne (Nat.one_le_pow k p (Fact.out : p.Prime).pos) (Ne.symm hpk1))]
    rw [hq, hmod1, pow_add, pow_one, mul_comm q (p ^ k), pow_mul, hk, one_pow, one_mul]

/-- **Unconditional abelian minus-part norm surjectivity (`Nm : Cl^T(H)⁻_p ↠ Cl^{T'}(H')⁻_p`):**
for EVERY finite Galois extension `H / H'` of CM number fields with `H / (maximalRealSubfield H')`
abelian (in particular whenever `H / F` is abelian CM with `F ⊆ H' ⊆ H`), EVERY odd prime `p ≠ 2`,
and EVERY finite `star`-stable `T'`, `ideleRayNorm` is SURJECTIVE on `minusPPart p` (even when
`H / H'` is unramified or wildly ramified, and with ZERO unramifiedness hypothesis on `T'`)! -/
theorem ideleRayNorm_surjective_on_minusPPart
    {H' H : Type} [Field H'] [NumberField H'] [IsCMField H']
    [Field H] [NumberField H] [IsCMField H] [Algebra H' H] [IsGalois H' H]
    [IsGalois (maximalRealSubfield H') H]
    [IsMulCommutative Gal(H / maximalRealSubfield H')]
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {T' : Set (New.FinPlace H')} (hT' : T'.Finite) (hT'_star : ∀ v, v ∈ T' ↔ star v ∈ T') :
    Function.Surjective
      (((ideleRayNorm H' H T').domRestrict
        (minusPPart p (starIdeleRayEquiv H (placesAboveSet H' H T')
          (placesAboveSet_star H' H hT'_star)))).codRestrict
        (minusPPart p (starIdeleRayEquiv H' T' hT'_star)) fun y ↦ by
          refine ⟨?_, ?_⟩
          · obtain ⟨k, hk⟩ := y.2.1
            exact ⟨k, by change (ideleRayNorm H' H T' y.1) ^ p ^ k = 1; rw [← map_pow, hk, map_one]⟩
          · change starIdeleRayEquiv H' T' hT'_star (ideleRayNorm H' H T' y.1) = (ideleRayNorm H' H T' y.1)⁻¹
            rw [← ideleRayNorm_star H' H hT'_star y.1, y.2.2, map_inv]) := by
  -- Strong induction on `[H : H']`: factor through a cyclic subextension `M / H'` of prime degree!
  suffices hmain : ∀ n : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [IsCMField K]
      [Field L] [NumberField L] [IsCMField L] [Algebra K L] [IsGalois K L]
      [IsGalois (maximalRealSubfield K) L] [IsMulCommutative Gal(L / maximalRealSubfield K)],
      Module.finrank K L = n →
      ∀ (TK : Set (New.FinPlace K)) (hTK : TK.Finite) (hTK_star : ∀ v, v ∈ TK ↔ star v ∈ TK),
      Function.Surjective
        (((ideleRayNorm K L TK).domRestrict
          (minusPPart p (starIdeleRayEquiv L (placesAboveSet K L TK)
            (placesAboveSet_star K L hTK_star)))).codRestrict
          (minusPPart p (starIdeleRayEquiv K TK hTK_star)) fun y ↦ by
            refine ⟨?_, ?_⟩
            · obtain ⟨k, hk⟩ := y.2.1
              exact ⟨k, by change (ideleRayNorm K L TK y.1) ^ p ^ k = 1; rw [← map_pow, hk, map_one]⟩
            · change starIdeleRayEquiv K TK hTK_star (ideleRayNorm K L TK y.1) = (ideleRayNorm K L TK y.1)⁻¹
              rw [← ideleRayNorm_star K L hTK_star y.1, y.2.2, map_inv]) from
    hmain (Module.finrank H' H) H' H rfl T' hT' hT'_star
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K L _ _ _ _ _ _ _ _ _ _ hn TK hTK hTK_star
    by_cases hcyc : IsCyclic Gal(L / K)
    · exact ideleRayNorm_surjective_on_minusPPart_of_isCyclic hcyc p hp hTK hTK_star
    · -- `Gal(L / K)` is finite abelian and not cyclic (so `n > 1`), hence has a proper subgroup `U`
      -- of prime index `q`: let `M = fixedField U`, then `M / K` is cyclic of degree `q` and `[L : M] < n`!
      have hcard_gal : Nat.card Gal(L / K) = n := by
        rw [IsGalois.card_aut_eq_finrank, hn]
      have hn1 : 1 < n := by
        have hpos : 0 < n := hn ▸ Module.finrank_pos
        by_contra hle
        have heq1 : n = 1 := by omega
        have hcard1 : Nat.card Gal(L / K) = 1 := hcard_gal.trans heq1
        have : Subsingleton Gal(L / K) := (Nat.card_eq_one_iff_unique.1 hcard1).1
        exact hcyc ⟨1, fun x ↦ ⟨0, Subsingleton.elim _ _⟩⟩
      -- `Gal(L / K)` is commutative (embeds into commutative `Gal(L / K⁺)`).
      let inclGal : Gal(L / K) →* Gal(L / maximalRealSubfield K) :=
        { toFun := fun σ ↦ { σ.toRingEquiv with commutes' := fun x ↦ σ.commutes (x : K) }
          map_one' := AlgEquiv.ext fun _ ↦ rfl
          map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }
      have hincl_inj : Function.Injective inclGal := fun σ₁ σ₂ h ↦
        AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun h x
      let _ : CommGroup Gal(L / K) :=
        { (inferInstance : Group Gal(L / K)) with
          mul_comm := fun σ τ ↦ hincl_inj (by
            rw [map_mul, map_mul]
            exact IsMulCommutative.is_comm.comm _ _) }
      -- Pick a prime `q ∣ Nat.card Gal(L / K)` and a character `χ : Gal(L / K) →* Multiplicative QZ`
      -- of order `q` (via Pontryagin duality `New.card_hom_QZ` + Cauchy's theorem!).
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have _ : Fact q.Prime := ⟨hq_prime⟩
      have _ : Finite (Additive Gal(L / K) →+ New.QZ) :=
        Nat.finite_of_card_ne_zero (by
          rw [New.card_hom_QZ, Nat.card_congr Additive.toMul, hcard_gal]; omega)
      let _ : Fintype (Multiplicative (Additive Gal(L / K) →+ New.QZ)) := Fintype.ofFinite _
      have hq_dual : q ∣ Fintype.card (Multiplicative (Additive Gal(L / K) →+ New.QZ)) := by
        rw [← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd, New.card_hom_QZ,
          Nat.card_congr Additive.toMul, hcard_gal]
        exact hq_dvd
      obtain ⟨χ_add, hχ_ord⟩ := exists_prime_orderOf_dvd_card q hq_dual
      let χ_hom : Additive Gal(L / K) →+ New.QZ := Multiplicative.toAdd χ_add
      let χ : Gal(L / K) →* Multiplicative New.QZ := χ_hom.toMultiplicative
      let U : Subgroup Gal(L / K) := χ.ker
      have hU_ne_top : U ≠ ⊤ := by
        intro htop
        have h1 : χ_add = 1 := by
          apply Multiplicative.toAdd.injective
          change χ_hom = 0
          ext g
          have hg : Additive.toMul g ∈ U := htop.symm ▸ Subgroup.mem_top (Additive.toMul g)
          exact ofAdd_eq_one.1 hg
        rw [h1, orderOf_one] at hχ_ord
        exact hq_prime.ne_one hχ_ord.symm
      have hχ_pow : ∀ g : Gal(L / K), χ g ^ q = 1 := fun g ↦ by
        have hq1 : χ_add ^ q = 1 := by rw [← hχ_ord, pow_orderOf_eq_one]
        have hq2 : q • χ_hom = 0 := by
          have := congrArg Multiplicative.toAdd hq1
          simpa [χ_hom] using this
        have hq3 : q • χ_hom (Additive.ofMul g) = 0 :=
          congrArg (fun f : Additive Gal(L / K) →+ New.QZ ↦ f (Additive.ofMul g)) hq2
        change (Multiplicative.ofAdd (χ_hom (Additive.ofMul g))) ^ q = 1
        rw [← ofAdd_nsmul, hq3, ofAdd_zero]
      -- Image of `χ` sits inside `{z : Multiplicative QZ | z ^ q = 1}` (cyclic of order `q`),
      -- so `Gal(L / K) ⧸ U` has order `q` (prime!), hence is cyclic!
      have hU_index : U.index = q := by
        have hcard_range : Nat.card χ.range = q := by
          have hsub_le : χ.range ≤ (powMonoidHom q : Multiplicative New.QZ →* Multiplicative New.QZ).ker :=
            fun _ ⟨g, hg⟩ ↦ hg ▸ hχ_pow g
          have hcard_ker : Nat.card (powMonoidHom q : Multiplicative New.QZ →* Multiplicative New.QZ).ker = q := by
            let _ : NeZero q := ⟨hq_prime.ne_zero⟩
            have hbij : Function.Bijective (fun x : ZMod q ↦
                (⟨Multiplicative.ofAdd (New.QZ.ofZMod q x), by
                  change Multiplicative.ofAdd (New.QZ.ofZMod q x) ^ q = 1
                  rw [← ofAdd_nsmul, ← map_nsmul, show q • x = 0 from by
                    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul], map_zero, ofAdd_zero]⟩ :
                  (powMonoidHom q : Multiplicative New.QZ →* Multiplicative New.QZ).ker)) := by
              refine ⟨fun x y h ↦ New.QZ.ofZMod_injective (Multiplicative.ofAdd.injective (congrArg Subtype.val h)), ?_⟩
              rintro ⟨z, hz⟩
              have hzq : q • z.toAdd = 0 := by
                have hz1 : z ^ q = 1 := hz
                have h2 := congrArg Multiplicative.toAdd hz1
                simpa using h2
              obtain ⟨r, hr⟩ := New.QZ.mk_surjective z.toAdd
              have hqr : New.QZ.mk ((q : ℚ) * r) = 0 := by
                rw [show (q : ℚ) * r = q • r by rw [nsmul_eq_mul], map_nsmul, hr, hzq]
              obtain ⟨k, hk⟩ := New.QZ.mk_eq_zero_iff.1 hqr
              refine ⟨(k : ZMod q), Subtype.ext ?_⟩
              apply Multiplicative.toAdd.injective
              change New.QZ.ofZMod q (k : ZMod q) = z.toAdd
              rw [← hr, New.QZ.ofZMod_apply]
              have hrk : r = (k : ℚ) / q := by
                have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq_prime.ne_zero
                field_simp [hq0]; linarith
              rw [hrk]
              have hdiff : ((k : ZMod q).val : ℚ) / q - (k : ℚ) / q =
                  ((((k : ZMod q).val : ℤ) - k : ℤ) / q : ℚ) := by push_cast; ring
              have hdvd_k : (q : ℤ) ∣ (((k : ZMod q).val : ℤ) - k) := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                simp
              obtain ⟨m, hm⟩ := hdvd_k
              rw [← sub_eq_zero, ← map_sub, New.QZ.mk_eq_zero_iff]
              refine ⟨m, ?_⟩
              rw [hdiff, hm]
              have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq_prime.ne_zero
              push_cast; field_simp [hq0]
            rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_zmod]
          have hdvd : Nat.card χ.range ∣ q := by
            rw [← hcard_ker]; exact Subgroup.card_dvd_of_le hsub_le
          rcases (Nat.dvd_prime hq_prime).1 hdvd with h1 | hq
          · exfalso
            have : Subsingleton χ.range := (Nat.card_eq_one_iff_unique.1 h1).1
            apply hU_ne_top; rw [eq_top_iff]; intro g _
            exact congrArg Subtype.val (Subsingleton.elim (⟨χ g, ⟨g, rfl⟩⟩ : χ.range) 1)
          · exact hq
        rw [Subgroup.index_eq_card]
        exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).toEquiv).trans hcard_range
      -- Intermediate CM field `M := IntermediateField.fixedField U` (`K ⊂ M ⊂ L`), which equals
      -- `IntermediateField.fixedField (U.map inclGal)` over `F = K⁺` (automatic `IsGalois F M`!).
      let F := maximalRealSubfield K
      let U_F : Subgroup Gal(L / F) := U.map inclGal
      have _ : U_F.Normal := ⟨fun _ hx g ↦ by
        rw [IsMulCommutative.is_comm.comm g, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
      let M_F : IntermediateField F L := IntermediateField.fixedField U_F
      let M : Type := M_F
      have hK_le_MF : ∀ x : K, algebraMap K L x ∈ M_F := by
        intro x ⟨_, σ, _, rfl⟩
        exact σ.commutes x
      let _ : Algebra K M :=
        (RingHom.codRestrict (algebraMap K L) M_F.toSubring hK_le_MF).toAlgebra
      have : IsScalarTower K M L := IsScalarTower.of_algebraMap_eq (R := K) (S := M) (A := L) fun _ ↦ rfl
      have hTow_FKM : @IsScalarTower (maximalRealSubfield K) K M Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
      have : IsScalarTower (maximalRealSubfield K) M L := inferInstance
      have : IsCMField M :=
        New.isCMField_of_forall_exists_conj K fun x : M ↦ by
          have hst_mem : star (x : L) ∈ M_F := fun ⟨g, hg⟩ ↦ by
            change (g : L →+* L) (star (x : L)) = star (x : L)
            rw [New.map_star_CM (g : L →+* L) (x : L)]
            exact congrArg star (x.2 ⟨g, hg⟩)
          refine ⟨⟨star (x : L), hst_mem⟩, fun φ : M →+* ℂ ↦ ?_⟩
          let _ : Algebra M ℂ := φ.toAlgebra
          let ψ : L →ₐ[M] ℂ := IsAlgClosed.lift
          have hψ : ∀ z : M, ψ (z : L) = φ z := fun z ↦ ψ.commutes z
          have h1 := New.map_star_complex ψ.toRingHom (x : L)
          rw [← hψ ⟨star (x : L), hst_mem⟩, ← hψ x]
          exact h1
      have hF_in_Mplus : ∀ x : F, algebraMap F M x ∈ maximalRealSubfield M := by
        intro x
        rw [New.mem_maximalRealSubfield_iff_star_eq]
        apply Subtype.ext
        have hst : ((star (algebraMap F M x) : M) : L) = star (algebraMap M L (algebraMap F M x)) :=
          New.map_star_CM (algebraMap M L) (algebraMap F M x)
        change ((star (algebraMap F M x) : M) : L) = algebraMap F L x
        rw [hst, ← IsScalarTower.algebraMap_apply F M L, IsScalarTower.algebraMap_apply F K L,
          ← New.map_star_CM (algebraMap K L) (algebraMap F K x)]
        exact congrArg (algebraMap K L) (New.mem_maximalRealSubfield_iff_star_eq.1 x.2)
      let _ : Algebra (maximalRealSubfield K) (maximalRealSubfield M) :=
        (RingHom.codRestrict (algebraMap F M) (maximalRealSubfield M).toSubring hF_in_Mplus).toAlgebra
      have : IsScalarTower (maximalRealSubfield K) (maximalRealSubfield M) L :=
        IsScalarTower.of_algebraMap_eq (R := maximalRealSubfield K) (S := maximalRealSubfield M) (A := L) fun _ ↦ rfl
      have hGal_FM : IsGalois (maximalRealSubfield K) M := IsGalois.of_fixedField_normal_subgroup U_F
      have : IsGalois K M := @IsGalois.tower_top_of_isGalois (maximalRealSubfield K) K M _ _ _ _ _ _ hTow_FKM hGal_FM
      have : IsGalois M L := IsGalois.tower_top_of_isGalois (maximalRealSubfield K) M L
      have : IsGalois (maximalRealSubfield M) L :=
        IsGalois.tower_top_of_isGalois (maximalRealSubfield K) (maximalRealSubfield M) L
      -- Both `Gal(M / F)` (quotient of abelian `Gal(L / F)`) and `Gal(L / M⁺)` (subgroup of `Gal(L / F)`) are abelian!
      have hComm_FM : IsMulCommutative Gal(M / maximalRealSubfield K) := by
        constructor; constructor; intro σ₁ σ₂
        obtain ⟨g₁, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := maximalRealSubfield K) (K₁ := M) (E := L) σ₁
        obtain ⟨g₂, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := maximalRealSubfield K) (K₁ := M) (E := L) σ₂
        rw [← map_mul, ← map_mul, IsMulCommutative.is_comm.comm g₁ g₂]
      have : IsMulCommutative Gal(L / maximalRealSubfield M) := by
        constructor; constructor; intro σ₁ σ₂
        let incM : Gal(L / maximalRealSubfield M) →* Gal(L / F) :=
          { toFun := fun σ ↦ { σ.toRingEquiv with
              commutes' := fun x ↦ σ.commutes ⟨algebraMap F M x, hF_in_Mplus x⟩ }
            map_one' := AlgEquiv.ext fun _ ↦ rfl
            map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }
        have hmul : incM (σ₁ * σ₂) = incM (σ₂ * σ₁) := by
          rw [map_mul, map_mul, IsMulCommutative.is_comm.comm]
        exact AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun hmul x
      have hcard_UF : Nat.card U_F = Nat.card U :=
        (Nat.card_congr (Equiv.ofBijective (fun u : U ↦ (⟨inclGal u.1, u.1, u.2, rfl⟩ : U_F))
          ⟨fun a b h ↦ Subtype.ext (hincl_inj (congrArg Subtype.val h)),
           fun ⟨_, u, hu, hEq⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hEq⟩⟩)).symm
      have hfin_ML_eq : Module.finrank M L = Nat.card U := by
        rw [IntermediateField.finrank_fixedField_eq_card U_F, hcard_UF]
      have hfin_KM : Module.finrank K M = q := by
        have hmul := Module.finrank_mul_finrank K M L
        rw [hfin_ML_eq, hn] at hmul
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup U
        rw [← Subgroup.index_eq_card, hU_index, hcard_gal] at hlag
        exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hmul.trans hlag)
      have hfin_ML_lt : Module.finrank M L < n := by
        have hmul := Module.finrank_mul_finrank K M L
        rw [hfin_KM, hn] at hmul
        have hpos : 0 < Module.finrank M L := Module.finrank_pos
        have hq2 : 2 ≤ q := hq_prime.two_le
        nlinarith
      have hM_cyc : IsCyclic Gal(M / K) := by
        have hcard : Nat.card Gal(M / K) = q := by
          rw [IsGalois.card_aut_eq_finrank, hfin_KM]
        exact isCyclic_of_prime_card hcard
      -- Apply cyclic base case to `M / K` and IH to `L / M`, then compose!
      let TM := placesAboveSet K M TK
      have hTM_fin : TM.Finite := placesAboveSet_finite K M hTK
      have hTM_star : ∀ v, v ∈ TM ↔ star v ∈ TM := placesAboveSet_star K M hTK_star
      have hTL_eq : placesAboveSet M L TM = placesAboveSet K L TK := by
        ext w
        change (w.below M).below K ∈ TK ↔ w.below K ∈ TK
        have hbb : (w.below M).below K = w.below K := by
          apply HeightOneSpectrum.ext
          change Ideal.comap (algebraMap (𝓞 K) (𝓞 M)) (Ideal.comap (algebraMap (𝓞 M) (𝓞 L)) w.asIdeal) =
            Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal
          rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
        rw [hbb]
      have hAlgEq : M_F.algebra' = (Algebra.ofSubsemiring (maximalRealSubfield K) : Algebra (maximalRealSubfield K) M) := by
        apply Algebra.algebra_ext; intro _; rfl
      have hGal_FM' : @IsGalois (maximalRealSubfield K) _ M _ (Algebra.ofSubsemiring _) :=
        hAlgEq ▸ hGal_FM
      have hComm_FM' : @IsMulCommutative (@AlgEquiv (maximalRealSubfield K) M M _ _ _
          (Algebra.ofSubsemiring _) (Algebra.ofSubsemiring _)) _ :=
        hAlgEq ▸ hComm_FM
      have hsurj_KM := @ideleRayNorm_surjective_on_minusPPart_of_isCyclic K M _ _ _ _ _ _ _ _ hGal_FM' hComm_FM'
        hM_cyc p _ hp TK hTK hTK_star
      have hsurj_ML := ih (Module.finrank M L) hfin_ML_lt M L rfl TM hTM_fin hTM_star
      intro x
      obtain ⟨y, hy⟩ := hsurj_KM x
      obtain ⟨z, hz⟩ := hsurj_ML y
      -- Transport `z` along `hTL_eq` and check `adeleNorm K L = adeleNorm K M ∘ adeleNorm M L`!
      obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective z.1
      let z' : New.IdeleRayClassGroup L ∅ (placesAboveSet K L TK) := QuotientGroup.mk b
      have hz'_mem : z' ∈ minusPPart p (starIdeleRayEquiv L (placesAboveSet K L TK)
          (placesAboveSet_star K L hTK_star)) := by
        have hz_mem := z.2
        rw [← hb] at hz_mem
        refine ⟨?_, ?_⟩
        · obtain ⟨k, hk⟩ := hz_mem.1
          refine ⟨k, ?_⟩
          rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk ⊢
          rwa [hTL_eq] at hk
        · change QuotientGroup.mk (star b) = (QuotientGroup.mk b)⁻¹
          rw [← QuotientGroup.mk_inv, QuotientGroup.eq]
          have h2 : QuotientGroup.mk (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup L ∅ (placesAboveSet M L TM)) (star b) =
              (QuotientGroup.mk b)⁻¹ := hz_mem.2
          rw [← QuotientGroup.mk_inv, QuotientGroup.eq] at h2
          rwa [hTL_eq] at h2
      refine ⟨⟨z', hz'_mem⟩, Subtype.ext ?_⟩
      change ideleRayNorm K L TK (QuotientGroup.mk b) = x.1
      rw [ideleRayNorm_mk]
      have hcomp : b.map (New.adeleNorm K L) = (b.map (New.adeleNorm M L)).map (New.adeleNorm K M) := by
        apply Units.ext
        change New.adeleNorm K L b.val = New.adeleNorm K M (New.adeleNorm M L b.val)
        exact (New.adeleNorm_adeleNorm (K := K) (L := M) (M := L) b.val).symm
      rw [hcomp]
      have hz_val : ideleRayNorm M L TM (QuotientGroup.mk b) = y.1 := by
        rw [hb]; exact congrArg Subtype.val hz
      rw [ideleRayNorm_mk] at hz_val
      have hy_val : ideleRayNorm K M TK y.1 = x.1 := congrArg Subtype.val hy
      rw [← hz_val, ideleRayNorm_mk] at hy_val
      exact hy_val

/-- **Exact minus-part quotient-by-norm cardinality (`#((Cl^T(H)⁻_p) / N_Δ) = #Cl^T(H)⁻_p / #Cl^{T'}(H')⁻_p`):**
combines capitulation injectivity (`ideleRayExtend_injective_on_minusPPart`) and abelian norm
surjectivity (`ideleRayNorm_surjective_on_minusPPart`). -/
theorem card_minusPPart_quot_norm_eq_div
    {H' H : Type} [Field H'] [NumberField H'] [IsCMField H']
    [Field H] [NumberField H] [IsCMField H] [Algebra H' H] [IsGalois H' H]
    [IsGalois (maximalRealSubfield H') H]
    [IsMulCommutative Gal(H / maximalRealSubfield H')]
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {T' : Set (New.FinPlace H')} (hT' : T'.Finite) (hT'_star : ∀ v, v ∈ T' ↔ star v ∈ T')
    (hsmooth : ∀ u : (𝓞 H)ˣ, IsOfFinOrder u →
      u ∈ smoothIntUnits H (placesAboveSet H' H T') → u = 1) :
    let T := placesAboveSet H' H T'
    let cH := starIdeleRayEquiv H T (placesAboveSet_star H' H hT'_star)
    let cH' := starIdeleRayEquiv H' T' hT'_star
    let M_H := minusPPart p cH
    let M_H' := minusPPart p cH'
    let normEnd : M_H →* M_H :=
      { toFun := fun y ↦ ⟨∏ σ : Gal(H / H'), galIdeleRayAut H' H T' σ y.1, by
          rw [← ideleRayExtend_comp_norm H' H T' y.1]
          refine ⟨?_, ?_⟩
          · obtain ⟨k, hk⟩ := y.2.1
            exact ⟨k, by rw [← map_pow, ← map_pow, hk, map_one, map_one]⟩
          · rw [← ideleRayExtend_star H' H hT'_star, ← ideleRayNorm_star H' H hT'_star,
              y.2.2, map_inv, map_inv]⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by
          simp only [Subgroup.coe_mul, map_mul, Finset.prod_mul_distrib]) }
    Nat.card (M_H ⧸ normEnd.range) * Nat.card M_H' = Nat.card M_H := by
  intro T cH cH' M_H M_H' normEnd
  let jM : M_H' →* M_H :=
    ((ideleRayExtend H' H T').domRestrict M_H').codRestrict M_H fun x ↦ by
      refine ⟨?_, ?_⟩
      · obtain ⟨k, hk⟩ := x.2.1
        exact ⟨k, by change (ideleRayExtend H' H T' x.1) ^ p ^ k = 1; rw [← map_pow, hk, map_one]⟩
      · change starIdeleRayEquiv H T (placesAboveSet_star H' H hT'_star) (ideleRayExtend H' H T' x.1) =
          (ideleRayExtend H' H T' x.1)⁻¹
        rw [← ideleRayExtend_star H' H hT'_star, x.2.2, map_inv]
  let nmM : M_H →* M_H' :=
    ((ideleRayNorm H' H T').domRestrict M_H).codRestrict M_H' fun y ↦ by
      refine ⟨?_, ?_⟩
      · obtain ⟨k, hk⟩ := y.2.1
        exact ⟨k, by change (ideleRayNorm H' H T' y.1) ^ p ^ k = 1; rw [← map_pow, hk, map_one]⟩
      · change starIdeleRayEquiv H' T' hT'_star (ideleRayNorm H' H T' y.1) = (ideleRayNorm H' H T' y.1)⁻¹
        rw [← ideleRayNorm_star H' H hT'_star, y.2.2, map_inv]
  have hj_inj : Function.Injective jM := fun a b hab ↦
    ideleRayExtend_injective_on_minusPPart p hp hT'_star hsmooth (congrArg Subtype.val hab)
  have hnm_surj : Function.Surjective nmM :=
    ideleRayNorm_surjective_on_minusPPart p hp hT' hT'_star
  have hcomp : normEnd = jM.comp nmM := by
    ext y
    exact (ideleRayExtend_comp_norm H' H T' y.1).symm
  have hrange : normEnd.range = jM.range := by
    rw [hcomp, MonoidHom.range_comp, MonoidHom.range_eq_top.2 hnm_surj, Subgroup.map_top]
  have hcard_range : Nat.card normEnd.range = Nat.card M_H' := by
    rw [hrange]
    exact (Nat.card_congr (Equiv.ofBijective (fun x : M_H' ↦ (⟨jM x, x, rfl⟩ : jM.range))
      ⟨fun a b h ↦ hj_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)).symm
  rw [← hcard_range]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup normEnd.range).symm

end CapitulationAndNormSurjectivity

/-! ## Section 3: Exact ramification-index lower bound on divisors modulo `j(Cl^{T'}(H'))` -/

section RamificationCancellation

variable {H' H : Type} [Field H'] [NumberField H'] [IsCMField H']
  [Field H] [NumberField H] [IsCMField H] [Algebra H' H] [IsGalois H' H]

/-- The canonical divisor-to-idelic-ray-class homomorphism on a set `S` of finite places of `H`:
sends `e_w ↦ [locIdele w (New.uniformizer w)]`. -/
def divToIdeleRay (S T : Set (New.FinPlace H)) :
    (S →₀ ℤ) →+ Additive (New.IdeleRayClassGroup H ∅ T) :=
  Finsupp.liftAddHom fun w : S ↦
    zmultiplesHom (Additive (New.IdeleRayClassGroup H ∅ T))
      (Additive.ofMul (QuotientGroup.mk (New.locIdele w.1 (New.uniformizer w.1))))

omit [IsCMField H] in
lemma divToIdeleRay_single (S T : Set (New.FinPlace H)) (w : S) (n : ℤ) :
    divToIdeleRay S T (Finsupp.single w n) =
      n • Additive.ofMul (QuotientGroup.mk (New.locIdele w.1 (New.uniformizer w.1))) := by
  simp [divToIdeleRay]

omit [IsCMField H] in
/-- Valuation of the `w`-component of `divToIdeleRay S T f` in `WithZero (Multiplicative ℤ)`
equals `exp (- f w)` modulo `rayIdeleSubgroup H ∅ T`! -/
private lemma exists_idele_of_divToIdeleRay {S T : Set (New.FinPlace H)} (f : S →₀ ℤ) :
    ∃ a : (𝔸f H)ˣ,
      divToIdeleRay S T f = Additive.ofMul (QuotientGroup.mk a) ∧
      (∀ w : S, Valued.v (a.val w.1) = WithZero.coe (Multiplicative.ofAdd (-(f w)))) ∧
      (∀ w : New.FinPlace H, w ∉ S → a.val w = 1) := by
  classical
  let a : (𝔸f H)ˣ := ∏ w ∈ f.support, (New.locIdele w.1 (New.uniformizer w.1)) ^ (f w)
  refine ⟨a, ?_, ?_, ?_⟩
  · have hsum : f = ∑ w ∈ f.support, Finsupp.single w (f w) := (Finsupp.sum_single f).symm
    conv_lhs => rw [hsum]
    rw [map_sum]
    have hterm (w : S) : divToIdeleRay S T (Finsupp.single w (f w)) =
        (f w) • Additive.ofMul (QuotientGroup.mk (New.locIdele w.1 (New.uniformizer w.1))) :=
      divToIdeleRay_single S T w (f w)
    simp_rw [hterm]
    have hmk : QuotientGroup.mk (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup H ∅ T) a =
        ∏ w ∈ f.support, (QuotientGroup.mk (New.locIdele w.1 (New.uniformizer w.1))) ^ (f w) := by
      change QuotientGroup.mk' (New.principalIdele.range ⊔ New.rayIdeleSubgroup H ∅ T) a = _
      simp only [a, map_prod, map_zpow]; rfl
    rw [hmk, ofMul_prod]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ofMul_zpow]
  · intro w
    have hval : New.ideleAt w.1 a = ∏ u ∈ f.support, (New.ideleAt w.1 (New.locIdele u.1 (New.uniformizer u.1))) ^ (f u) := by
      simp only [a, map_prod, map_zpow]
    change Valued.v (New.ideleAt w.1 a).val = _
    rw [hval]
    have hcoe : (∏ u ∈ f.support, (New.ideleAt w.1 (New.locIdele u.1 (New.uniformizer u.1))) ^ (f u)).val =
        ∏ u ∈ f.support, ((New.ideleAt w.1 (New.locIdele u.1 (New.uniformizer u.1))) ^ (f u)).val :=
      map_prod (Units.coeHom (New.LocField w.1)) _ f.support
    rw [hcoe, map_prod]
    by_cases hw : w ∈ f.support
    · rw [Finset.prod_eq_single w]
      · rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
        change Valued.v ((New.locIdele w.1 (New.uniformizer w.1)).val w.1) ^ (f w) = _
        rw [New.locIdele_apply_self, New.v_uniformizer]
        change (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ (f w) = _
        rw [← WithZero.coe_zpow, ← ofAdd_zsmul]
        congr 1; simp
      · intro u _ hu
        rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
        change Valued.v ((New.locIdele u.1 (New.uniformizer u.1)).val w.1) ^ (f u) = 1
        rw [New.locIdele_apply_of_ne (fun heq ↦ hu (Subtype.ext heq.symm)), map_one, one_zpow]
      · intro hnot; exact absurd hw hnot
    · have hf0 : f w = 0 := Finsupp.notMem_support_iff.1 hw
      rw [hf0, neg_zero]
      refine Finset.prod_eq_one fun u hu ↦ ?_
      have hne : u ≠ w := fun heq ↦ hw (heq ▸ hu)
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
      change Valued.v ((New.locIdele u.1 (New.uniformizer u.1)).val w.1) ^ (f u) = 1
      rw [New.locIdele_apply_of_ne (fun heq ↦ hne (Subtype.ext heq.symm)), map_one, one_zpow]
  · intro w hw
    have hval : New.ideleAt w a = ∏ u ∈ f.support, (New.ideleAt w (New.locIdele u.1 (New.uniformizer u.1))) ^ (f u) := by
      simp only [a, map_prod, map_zpow]
    change (New.ideleAt w a).val = 1
    rw [hval]
    have hcoe : (∏ u ∈ f.support, (New.ideleAt w (New.locIdele u.1 (New.uniformizer u.1))) ^ (f u)).val =
        ∏ u ∈ f.support, ((New.ideleAt w (New.locIdele u.1 (New.uniformizer u.1))) ^ (f u)).val :=
      map_prod (Units.coeHom (New.LocField w)) _ f.support
    rw [hcoe]
    refine Finset.prod_eq_one fun u _ ↦ ?_
    rw [Units.val_zpow_eq_zpow_val]
    change ((New.locIdele u.1 (New.uniformizer u.1)).val w) ^ (f u) = 1
    rw [New.locIdele_apply_of_ne (fun heq ↦ hw (by rw [heq]; exact u.2)), one_zpow]

/-- Impose splitting at the primes of `S` on the smoothed ray class group. -/
def splitIdeleRay (S T : Set (FinPlace H)) :
    Additive (IdeleRayClassGroup H ∅ T) →ₗ[ℤ] Additive (IdeleRayClassGroup H S T) :=
  let h : rayIdeleSubgroup H ∅ T ≤ rayIdeleSubgroup H S T :=
    fun _ ha ↦ ⟨ha.1, fun w hw ↦ ha.2 w fun hwT ↦ hw (Or.inr (by simpa using hwT))⟩
  (QuotientGroup.map _ _ (MonoidHom.id _) (sup_le_sup_left h principalIdele.range)).toAdditive.toIntLinearMap

omit [IsCMField H] in
/-- The full kernel of splitting at a finite set of primes is generated by their
uniformizer classes. Representatives may satisfy a nonempty smoothing modulus. -/
theorem ker_splitIdeleRay (S T : Set (FinPlace H)) [Finite S] (dis : Disjoint S T) :
    LinearMap.ker (splitIdeleRay S T) = LinearMap.range (divToIdeleRay S T).toIntLinearMap := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective x.toMul
    have hax : x = Additive.ofMul (QuotientGroup.mk a) := congrArg Additive.ofMul ha.symm
    rw [hax] at hx ⊢
    change (QuotientGroup.mk a : IdeleRayClassGroup H S T) = 1 at hx
    obtain ⟨_,⟨α,rfl⟩,u,hu,rfl⟩ := Subgroup.mem_sup.mp ((QuotientGroup.eq_one_iff a).mp hx)
    let d : S →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun w ↦ -WithZero.log (Valued.v (u.val w.val)))
    obtain ⟨v,hv,ordv,away⟩ := exists_idele_of_divToIdeleRay (T := T) d
    refine ⟨d,?_⟩
    have hunit : v⁻¹ * u ∈ rayIdeleSubgroup H ∅ T := by
      constructor
      · intro w hw
        have hwS : w ∉ S := fun h ↦ Set.disjoint_left.mp dis h hw
        have hvw : ideleAt w v = 1 := Units.ext (away w hwS)
        change Valued.v ((ideleAt w (v⁻¹ * u)).val - 1) < 1
        rw [map_mul, map_inv, hvw, inv_one, one_mul]
        exact hu.1 w hw
      · intro w hw
        have hval : Valued.v (v.val w) = Valued.v (u.val w) := by
          by_cases h : w ∈ S
          · rw [ordv ⟨w,h⟩]
            change WithZero.exp (-(-WithZero.log (Valued.v (u.val w)))) = _
            rw [neg_neg, WithZero.exp_log (show Valued.v (u.val w) ≠ 0 by
              change Valued.v (ideleAt w u).val ≠ 0; simp)]
          · rw [away w h, map_one, hu.2 w (fun h' ↦ h'.elim h (fun hT ↦ hw (Or.inr hT)))]
        change Valued.v ((ideleAt w (v⁻¹ * u)).val) = 1
        change Valued.v (ideleAt w v).val = Valued.v (ideleAt w u).val at hval
        rw [map_mul,map_inv,Units.val_mul,Units.val_inv_eq_inv_val,map_mul,map_inv₀,hval,inv_mul_cancel₀ (by simp)]
    have hprincipal : (QuotientGroup.mk (principalIdele α) : IdeleRayClassGroup H ∅ T) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ⟨α,rfl⟩)
    change divToIdeleRay S T d = _
    rw [hv,QuotientGroup.mk_mul,hprincipal,one_mul]
    exact congrArg Additive.ofMul (QuotientGroup.eq.mpr (Subgroup.mem_sup_right hunit))
  · rintro ⟨d,rfl⟩
    change splitIdeleRay S T (divToIdeleRay S T d) = 0
    rw [← Finsupp.sum_single d, Finsupp.sum, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro w _
    rw [divToIdeleRay_single, map_zsmul]
    have hz : splitIdeleRay S T (Additive.ofMul (QuotientGroup.mk (locIdele w.val (uniformizer w.val)))) = 0 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right
        (locIdele_mem_rayIdeleSubgroup_of_mem_left dis w.property _))
    rw [hz, zsmul_zero]

/-- **Exact ramification-index divisibility on anti-invariant `S`-divisors lying in `j(Cl^{T'}(H'))`:**
if `S` is a `Gal(H / H')`-fixed, `star`-stable set of finite places of `H` disjoint from `T = placesAboveSet H' H T'`,
`smoothIntUnits H T` is torsion-free, and `f : S →₀ ℤ` is anti-invariant (`f (star w) = -f w`)
with `divToIdeleRay S T f ∈ (ideleRayExtend H' H T').range`, then for EVERY `w ∈ S`:
`((w.1.asIdeal.ramificationIdx (𝓞 H') : ℕ) : ℤ) ∣ 2 * f w`! -/
theorem ramificationIdx_dvd_of_divToIdeleRay_mem_extend
    {S : Set (New.FinPlace H)} {T' : Set (New.FinPlace H')}
    (hT'_star : ∀ v, v ∈ T' ↔ star v ∈ T')
    (hS_star : ∀ w, w ∈ S ↔ star w ∈ S)
    (hDisj : Disjoint S (placesAboveSet H' H T'))
    (hS_fix : ∀ (σ : Gal(H / H')) (w : New.FinPlace H), w ∈ S → σ • w = w)
    (hsmooth : ∀ u : (𝓞 H)ˣ, IsOfFinOrder u →
      u ∈ smoothIntUnits H (placesAboveSet H' H T') → u = 1)
    (f : S →₀ ℤ)
    (hf_anti : ∀ w : S, f ⟨star w.1, (hS_star w.1).1 w.2⟩ = - f w)
    (hmem : Additive.toMul (divToIdeleRay S (placesAboveSet H' H T') f) ∈
      (ideleRayExtend H' H T').range) :
    ∀ w : S, ((w.1.asIdeal.ramificationIdx (𝓞 H') : ℕ) : ℤ) ∣ 2 * f w := by
  let T := placesAboveSet H' H T'
  have hT_star : ∀ w, w ∈ T ↔ star w ∈ T := placesAboveSet_star H' H hT'_star
  have hreal : smoothIntUnits H T ≤ realUnitsSubgroup H :=
    smoothIntUnits_le_realUnitsSubgroup hT_star hsmooth
  obtain ⟨a, ha_eq, ha_v, ha_off⟩ := exists_idele_of_divToIdeleRay (T := placesAboveSet H' H T') f
  obtain ⟨x, hx⟩ := hmem
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
  rw [ha_eq, toMul_ofMul, ideleRayExtend_mk, QuotientGroup.eq] at hx
  -- `b_H⁻¹ * a = principalIdele α * u` with `u ∈ rayIdeleSubgroup H ∅ T`.
  obtain ⟨_, ⟨α, rfl⟩, u, hu, hαu⟩ := Subgroup.mem_sup.1 hx
  have hstab_T : ∀ (σ : Gal(H/H')) w, w ∈ T → σ • w ∈ T :=
    fun σ w hw ↦ by change (σ • w).below H' ∈ T'; rwa [gal_smul_below σ w]
  -- Key observation: `a * (star a)⁻¹` has valuation `exp (-2 f w)` at `w ∈ S` and equals `1` off `S`,
  -- AND `σ (a) * a⁻¹ ∈ rayIdeleSubgroup H ∅ T` because `σ` fixes every `w ∈ S` and `a = 1` on `T`!
  have hσ_a_ray : ∀ σ : Gal(H / H'),
      a.map (New.adeleMap (σ : H →+* H)).toMonoidHom * a⁻¹ ∈ New.rayIdeleSubgroup H ∅ T := by
    intro σ
    have hcomap_eq : ∀ w : New.FinPlace H, w.comap (σ : H →+* H) = σ⁻¹ • w := fun w ↦
      GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul σ w
    refine ⟨fun w hw ↦ ?_, fun w _ ↦ ?_⟩
    · -- On `T`: `w ∉ S` and `σ⁻¹ • w ∉ S`, so both components equal `1`!
      have hwS : w ∉ S := Set.disjoint_right.1 hDisj hw
      have hσwS : w.comap (σ : H →+* H) ∉ S := by
        intro hmemS
        have h1 : σ • (w.comap (σ : H →+* H)) = w := by rw [hcomap_eq, smul_inv_smul]
        rw [hS_fix σ _ hmemS] at h1
        exact hwS (h1 ▸ hmemS)
      have ha1 : (a.map (New.adeleMap (σ : H →+* H)).toMonoidHom).val w = 1 := by
        change (New.adeleMap (σ : H →+* H) a.val) w = 1
        rw [New.adeleMap_apply (σ : H →+* H) rfl a.val, ha_off _ hσwS, map_one]
      have ha2 : (a⁻¹).val w = 1 := by
        have hmul : a.val w * (a⁻¹).val w = 1 := by
          change (a.val * a⁻¹.val) w = 1; rw [Units.mul_inv]; rfl
        rw [ha_off w hwS, one_mul] at hmul; exact hmul
      change Valued.v ((a.map (New.adeleMap (σ : H →+* H)).toMonoidHom).val w * (a⁻¹).val w - 1) < 1
      rw [ha1, ha2, mul_one, sub_self, map_zero]
      exact zero_lt_one
    · -- Everywhere: `v_w(σ(a)) = v_{σ⁻¹ • w}(a) = v_w(a)` because `σ⁻¹` fixes every `w ∈ S`!
      change Valued.v ((a.map (New.adeleMap (σ : H →+* H)).toMonoidHom).val w * (a⁻¹).val w) = 1
      rw [map_mul]
      have h1 : Valued.v ((a.map (New.adeleMap (σ : H →+* H)).toMonoidHom).val w) =
          Valued.v (a.val (w.comap (σ : H →+* H))) := by
        change Valued.v ((New.adeleMap (σ : H →+* H) a.val) w) = _
        rw [New.adeleMap_apply (σ : H →+* H) rfl a.val, New.v_locMap_eq_of_surjective _ _ σ.surjective]
      have h2 : Valued.v (a.val (w.comap (σ : H →+* H))) = Valued.v (a.val w) := by
        by_cases hwS : w ∈ S
        · have hfix : w.comap (σ : H →+* H) = w := by rw [hcomap_eq, hS_fix σ⁻¹ w hwS]
          rw [hfix]
        · have hσwS : w.comap (σ : H →+* H) ∉ S := by
            intro hmemS
            have h1' : σ • (w.comap (σ : H →+* H)) = w := by rw [hcomap_eq, smul_inv_smul]
            rw [hS_fix σ _ hmemS] at h1'
            exact hwS (h1' ▸ hmemS)
          rw [ha_off _ hσwS, ha_off w hwS, map_one, map_one]
      rw [h1, h2, ← map_mul]
      have hmul : a.val w * (a⁻¹).val w = 1 := by
        change (a.val * a⁻¹.val) w = 1; rw [Units.mul_inv]; rfl
      rw [hmul, map_one]
  -- Therefore, for every `σ : Gal(H / H')`, `σ α / α ∈ smoothIntUnits H T ≤ realUnitsSubgroup H`!
  have hcocycle_real : ∀ σ : Gal(H / H'), star (σ (α : H) / (α : H)) = σ (α : H) / (α : H) := by
    intro σ
    let bH : (𝔸f H)ˣ := b.map (New.finAdeleIncl H' H).toMonoidHom
    have hσ_bH : bH.map (New.adeleMap (σ : H →+* H)).toMonoidHom = bH := by
      apply Units.ext
      change New.adeleMap (σ : H →+* H) (New.adeleMap (algebraMap H' H) b.val) =
        New.adeleMap (algebraMap H' H) b.val
      rw [New.adeleMap_adeleMap]
      have hcomp : (σ : H →+* H).comp (algebraMap H' H) = algebraMap H' H :=
        RingHom.ext fun z ↦ σ.commutes z
      rw [hcomp]
    have hσ_eq : New.principalIdele (α.map (σ : H →+* H).toMonoidHom) *
        u.map (New.adeleMap (σ : H →+* H)).toMonoidHom =
        bH⁻¹ * a.map (New.adeleMap (σ : H →+* H)).toMonoidHom := by
      have h1 := congrArg (Units.map (New.adeleMap (σ : H →+* H)).toMonoidHom) hαu
      rw [map_mul, map_mul, map_inv, hσ_bH] at h1
      have hprin : (New.principalIdele α).map (New.adeleMap (σ : H →+* H)).toMonoidHom =
          New.principalIdele (α.map (σ : H →+* H).toMonoidHom) :=
        Units.ext (New.adeleMap_algebraMap (σ : H →+* H) (α : H))
      rwa [hprin] at h1
    let cσ : Hˣ := α.map (σ : H →+* H).toMonoidHom * α⁻¹
    have hcσ_ray : New.principalIdele cσ ∈ New.rayIdeleSubgroup H ∅ T := by
      have hmul : New.principalIdele cσ =
          (a.map (New.adeleMap (σ : H →+* H)).toMonoidHom * a⁻¹) *
            (u * (u.map (New.adeleMap (σ : H →+* H)).toMonoidHom)⁻¹) := by
        rw [map_mul, map_inv]
        have hα_solve : New.principalIdele α = bH⁻¹ * a * u⁻¹ := by
          apply mul_right_cancel (b := u); rw [mul_assoc, inv_mul_cancel, mul_one]; exact hαu
        have hσα_solve : New.principalIdele (α.map (σ : H →+* H).toMonoidHom) =
            bH⁻¹ * a.map (New.adeleMap (σ : H →+* H)).toMonoidHom *
              (u.map (New.adeleMap (σ : H →+* H)).toMonoidHom)⁻¹ := by
          apply mul_right_cancel (b := u.map (New.adeleMap (σ : H →+* H)).toMonoidHom)
          rw [mul_assoc, inv_mul_cancel, mul_one]; exact hσ_eq
        rw [hσα_solve, hα_solve]
        simp only [mul_inv_rev, inv_inv]
        calc bH⁻¹ * a.map (New.adeleMap (σ : H →+* H)).toMonoidHom *
                (u.map (New.adeleMap (σ : H →+* H)).toMonoidHom)⁻¹ * (u * (a⁻¹ * bH))
            = (bH⁻¹ * bH) * (a.map (New.adeleMap (σ : H →+* H)).toMonoidHom * a⁻¹) *
                (u * (u.map (New.adeleMap (σ : H →+* H)).toMonoidHom)⁻¹) := by ac_rfl
          _ = _ := by rw [inv_mul_cancel, one_mul]
      rw [hmul]
      exact (New.rayIdeleSubgroup H ∅ T).mul_mem (hσ_a_ray σ)
        ((New.rayIdeleSubgroup H ∅ T).mul_mem hu
          ((New.rayIdeleSubgroup H ∅ T).inv_mem
            (CMRay.transport_mem_ray σ (fun _ h ↦ False.elim h) (hstab_T σ⁻¹) (hstab_T σ) hu)))
    have hcσ_unit : New.principalIdele cσ ∈ New.idelesUnitOff (K := H) ∅ := by
      rw [New.mem_idelesUnitOff]
      intro w _
      by_cases hw : w ∈ T
      · exact New.valued_eq_one_of_sub_one_lt_one (hcσ_ray.1 w hw)
      · exact hcσ_ray.2 w (by simp [hw])
    obtain ⟨uσ, huσ⟩ := (principalIdele_mem_idelesUnitOff_empty_iff).1 hcσ_unit
    have huσ_mem : uσ ∈ smoothIntUnits H T := by
      intro w hw
      have hlt : Valued.v (((New.principalIdele cσ).val w : New.LocField w) - 1) < 1 :=
        hcσ_ray.1 w hw
      have hcoe : ((cσ : H) : H) = ((uσ : 𝓞 H) : H) := congrArg Units.val huσ
      have hv_lt : w.intValuation ((uσ : 𝓞 H) - 1) < 1 := by
        rw [← HeightOneSpectrum.valuation_of_algebraMap (R := 𝓞 H) (K := H),
          ← New.v_algebraMap_eq_valuation (w := w)]
        have hsub_coe : (((uσ : 𝓞 H) - 1 : 𝓞 H) : H) = (cσ : H) - 1 := by
          change ((uσ : 𝓞 H) : H) - 1 = (cσ : H) - 1
          rw [hcoe]
        change Valued.v (algebraMap H (New.LocField w) (((uσ : 𝓞 H) - 1 : 𝓞 H) : H)) < 1
        rw [hsub_coe, map_sub, map_one]
        exact hlt
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem w _).1 hv_lt
    obtain ⟨vσ, hvσ⟩ := hreal huσ_mem
    have hval_eq : σ (α : H) / (α : H) = ((uσ : 𝓞 H) : H) := by
      have h1 : (cσ : H) = σ (α : H) / (α : H) := by simp [cσ, div_eq_mul_inv]
      exact h1.symm.trans (congrArg Units.val huσ)
    rw [hval_eq, ← hvσ]
    exact IsCMField.complexConj_eq_self_iff H _ |>.2
      ((vσ : 𝓞 (maximalRealSubfield H)) : maximalRealSubfield H).2
  -- Hence `β := α / star α` is `Gal(H / H')`-fixed, so `β = algebraMap H' H β₀` for `β₀ : H'ˣ`!
  let β : Hˣ := α * (star α)⁻¹
  have hβ_fix : ∀ σ : Gal(H/H'), σ (β : H) = (β : H) := by
    intro σ
    have h1 : σ (β : H) / (β : H) = (σ (α : H) / (α : H)) / star (σ (α : H) / (α : H)) := by
      have hβval : (β : H) = (α : H) / star (α : H) := by
        change (α : H) * (((star α)⁻¹ : Hˣ) : H) = (α : H) / star (α : H)
        rw [div_eq_mul_inv, Units.val_inv_eq_inv_val]; rfl
      have hσ_star : σ (star (α : H)) = star (σ (α : H)) := New.map_star_CM (σ : H →+* H) (α : H)
      rw [hβval, map_div₀, hσ_star, star_div₀]
      field_simp [α.ne_zero, (star α).ne_zero, map_ne_zero_iff (σ : H →+* H) σ.injective |>.2 α.ne_zero]
    rw [hcocycle_real σ, div_self (div_ne_zero (σ.injective.ne α.ne_zero |> fun _ ↦ by simp) α.ne_zero)] at h1
    exact (div_eq_one_iff_eq β.ne_zero).1 h1
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : H', algebraMap H' H β₀ = (β : H) := by
    have hmem' : (β : H) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(H/H')) :=
      fun ⟨σ, _⟩ ↦ hβ_fix σ
    rw [IsGalois.fixedField_top] at hmem'
    exact hmem'
  have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ β.ne_zero (by rw [← hβ₀, h0, map_zero])
  let β₀u : H'ˣ := Units.mk0 β₀ hβ₀_ne
  -- Now compare valuations at ANY `w : S`:
  -- `a * (star a)⁻¹ = finAdeleIncl (b * (star b)⁻¹ * β₀u) * (u * (star u)⁻¹)`!
  intro w
  let z' : (𝔸f H')ˣ := b * (star b)⁻¹ * New.principalIdele β₀u
  have hrel : a * (star a)⁻¹ = z'.map (New.finAdeleIncl H' H).toMonoidHom * (u * (star u)⁻¹) := by
    have hprinβ : (New.principalIdele β₀u).map (New.finAdeleIncl H' H).toMonoidHom = New.principalIdele β := by
      apply Units.ext
      change New.adeleMap (algebraMap H' H) ((β₀ : H') : 𝔸f H') = ((β : H) : 𝔸f H)
      rw [New.adeleMap_algebraMap, hβ₀]
    have hstar_b : (star b).map (New.finAdeleIncl H' H).toMonoidHom =
        star (b.map (New.finAdeleIncl H' H).toMonoidHom) :=
      Units.ext (New.adeleMap_star (algebraMap H' H) b.val)
    have hstar_eq : New.principalIdele (star α) * star u =
        (star (b.map (New.finAdeleIncl H' H).toMonoidHom))⁻¹ * star a := by
      have h1 := congrArg star hαu
      rw [star_mul, star_mul, star_inv, mul_comm, mul_comm (star a)] at h1
      have hsp : star (New.principalIdele α) = New.principalIdele (star α) := by
        apply Units.ext; change star ((α : H) : 𝔸f H) = ((star α : Hˣ) : H); simp
      rwa [hsp] at h1
    have ha_eq' : a = b.map (New.finAdeleIncl H' H).toMonoidHom * (New.principalIdele α * u) := by
      rw [hαu]; group
    have hstara_eq' : star a = star (b.map (New.finAdeleIncl H' H).toMonoidHom) *
        (New.principalIdele (star α) * star u) := by
      rw [hstar_eq]; group
    calc a * (star a)⁻¹
        = (b.map (New.finAdeleIncl H' H).toMonoidHom * (New.principalIdele α * u)) *
          (star (b.map (New.finAdeleIncl H' H).toMonoidHom) * (New.principalIdele (star α) * star u))⁻¹ := by
            rw [← ha_eq', ← hstara_eq']
      _ = z'.map (New.finAdeleIncl H' H).toMonoidHom * (u * (star u)⁻¹) := by
            simp only [z', map_mul, map_inv, hprinβ, hstar_b]
            change _ = _ * New.principalIdele (α * (star α)⁻¹) * _
            rw [map_mul, map_inv]
            simp only [mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
  -- Take `Valued.v` at `w.1`:
  have hu_v : Valued.v ((u * (star u)⁻¹).val w.1) = 1 := by
    have hwT : w.1 ∉ placesAboveSet H' H T' := Set.disjoint_left.1 hDisj w.2
    have hswT : star w.1 ∉ placesAboveSet H' H T' := fun h ↦ hwT ((hT_star w.1).2 h)
    have hu1 : Valued.v (u.val w.1) = 1 := hu.2 w.1 (by simp [hwT])
    have hu2 : Valued.v ((star u).val w.1) = 1 := by
      have h := New.v_star_apply (x := u.val) (w := w.1)
      change Valued.v ((star u.val) w.1) = 1
      rw [h]; exact hu.2 (star w.1) (by simp [hswT])
    have hmul_inv : Valued.v ((star u)⁻¹.val w.1) = 1 := by
      have h1 : (star u).val w.1 * (star u)⁻¹.val w.1 = 1 := by
        change ((star u).val * (star u)⁻¹.val) w.1 = 1; rw [Units.mul_inv]; rfl
      have h2 := congrArg Valued.v h1
      rw [map_mul, map_one, hu2, one_mul] at h2; exact h2
    change Valued.v (u.val w.1 * (star u)⁻¹.val w.1) = 1
    rw [map_mul, hu1, hmul_inv, mul_one]
  have hlhs_v : Valued.v ((a * (star a)⁻¹).val w.1) =
      WithZero.coe (Multiplicative.ofAdd (-(2 * f w))) := by
    have hstar_v : Valued.v ((star a).val w.1) = WithZero.coe (Multiplicative.ofAdd (f w)) := by
      have h := New.v_star_apply (x := a.val) (w := w.1)
      change Valued.v ((star a.val) w.1) = _
      rw [h, ha_v ⟨star w.1, (hS_star w.1).1 w.2⟩, hf_anti w, neg_neg]
    have hstar_inv_v : Valued.v ((star a)⁻¹.val w.1) =
        WithZero.coe (Multiplicative.ofAdd (-(f w))) := by
      have h1 : (star a).val w.1 * (star a)⁻¹.val w.1 = 1 := by
        change ((star a).val * (star a)⁻¹.val) w.1 = 1; rw [Units.mul_inv]; rfl
      have h2 := congrArg Valued.v h1
      rw [map_mul, map_one, hstar_v] at h2
      apply mul_left_cancel₀ (WithZero.coe_ne_zero (a := Multiplicative.ofAdd (f w)))
      rw [h2, ← WithZero.coe_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero]
      rfl
    change Valued.v (a.val w.1 * (star a)⁻¹.val w.1) = _
    rw [map_mul, ha_v w, hstar_inv_v, ← WithZero.coe_mul, ← ofAdd_add]
    congr 2; ring
  have hrhs_v : Valued.v ((z'.map (New.finAdeleIncl H' H).toMonoidHom).val w.1) =
      Valued.v (z'.val (w.1.below H')) ^ w.1.asIdeal.ramificationIdx (𝓞 H') := by
    change Valued.v ((New.adeleMap (algebraMap H' H) z'.val) w.1) = _
    rw [New.adeleMap_apply (algebraMap H' H) (w := w.1) rfl z'.val]
    obtain ⟨e, he_ne, he_pow⟩ := New.exists_v_locMap_eq_pow (algebraMap H' H) (w := w.1) rfl
    have he_eq : e = w.1.asIdeal.ramificationIdx (𝓞 H') := by
      obtain ⟨π₀, hπ₀⟩ := (w.1.below H').intValuation_exists_uniformizer
      have h1 := he_pow (algebraMap H' (New.LocField (w.1.below H')) (π₀ : H'))
      have h_lhs : Valued.v (New.locMap (algebraMap H' H) (w := w.1) rfl
          (algebraMap H' (New.LocField (w.1.below H')) (π₀ : H'))) =
          WithZero.coe (Multiplicative.ofAdd (-(w.1.asIdeal.ramificationIdx (𝓞 H') : ℤ))) := by
        rw [New.locMap_algebraMap, New.v_algebraMap_eq_valuation]
        have : w.1.asIdeal.LiesOver (w.1.below H').asIdeal := ⟨rfl⟩
        have h2 := HeightOneSpectrum.valuation_liesOver H (w.1.below H') w.1 (π₀ : H')
        rw [← h2, HeightOneSpectrum.valuation_of_algebraMap, hπ₀]
        change (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ w.1.asIdeal.ramificationIdx (𝓞 H') = _
        rw [← WithZero.coe_pow, ← ofAdd_nsmul]
        congr 1; simp
      have h_rhs : Valued.v (algebraMap H' (New.LocField (w.1.below H')) (π₀ : H')) ^ e =
          WithZero.coe (Multiplicative.ofAdd (-(e : ℤ))) := by
        rw [New.v_algebraMap_eq_valuation, HeightOneSpectrum.valuation_of_algebraMap, hπ₀]
        change (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ e = _
        rw [← WithZero.coe_pow, ← ofAdd_nsmul]
        congr 1; simp
      rw [h_lhs, h_rhs] at h1
      have h2 := congrArg Multiplicative.toAdd (WithZero.coe_injective h1)
      simp only [toAdd_ofAdd] at h2
      omega
    rw [← he_eq]
    exact he_pow (z'.val (w.1.below H'))
  have hv_eq := congrArg (fun x : (𝔸f H)ˣ ↦ Valued.v (x.val w.1)) hrel
  rw [hlhs_v] at hv_eq
  change _ = Valued.v ((z'.map (New.finAdeleIncl H' H).toMonoidHom).val w.1 * (u * (star u)⁻¹).val w.1) at hv_eq
  rw [map_mul, hrhs_v, hu_v, mul_one] at hv_eq
  -- `Valued.v (z'.val (w.1.below H'))` is nonzero, hence `= (Multiplicative.ofAdd m : WithZero (Multiplicative ℤ))`!
  have hz'_ne : Valued.v (z'.val (w.1.below H')) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (w.1.asIdeal.ramificationIdx_pos (𝓞 H')).ne'] at hv_eq
    exact WithZero.coe_ne_zero hv_eq
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.1 hz'_ne
  rw [← hm, ← WithZero.coe_pow] at hv_eq
  have hmul_eq : Multiplicative.ofAdd (-(2 * f w)) = m ^ w.1.asIdeal.ramificationIdx (𝓞 H') :=
    WithZero.coe_injective hv_eq
  have hadd_eq : -(2 * f w) = (w.1.asIdeal.ramificationIdx (𝓞 H') : ℤ) * Multiplicative.toAdd m := by
    have h1 := congrArg Multiplicative.toAdd hmul_eq
    simp only [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul] at h1
    exact h1
  exact ⟨-Multiplicative.toAdd m, by linarith⟩

/-- **Odd-prime `p`-primary minus-part ramification-index divisibility:**
if `p ≠ 2`, `S` is `Gal(H / H')`-fixed and `star`-stable, disjoint from `T = placesAboveSet H' H T'`,
`w.asIdeal.ramificationIdx (𝓞 H')` is a `p`-power (or merely coprime to `2 * m'`, where `m'` is the
prime-to-`p` part of `#Cl^T(H)`), and the image of an anti-invariant `f : S →₀ ℤ` in
`minusPPart p (Cl^T(H))` lies in `(j ∘ Nm).range`, then `e(w | w') ∣ f w` for every `w ∈ S`! -/
theorem ramificationIdx_dvd_of_divToIdeleRay_mem_norm_minusPPart
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {S : Set (New.FinPlace H)} {T' : Set (New.FinPlace H')}
    (hT' : T'.Finite) (hT'_star : ∀ v, v ∈ T' ↔ star v ∈ T')
    (hS_star : ∀ w, w ∈ S ↔ star w ∈ S)
    (hDisj : Disjoint S (placesAboveSet H' H T'))
    (hS_fix : ∀ (σ : Gal(H / H')) (w : New.FinPlace H), w ∈ S → σ • w = w)
    (hsmooth : ∀ u : (𝓞 H)ˣ, IsOfFinOrder u →
      u ∈ smoothIntUnits H (placesAboveSet H' H T') → u = 1)
    (he_pow : ∀ w : S, ∃ k : ℕ, w.1.asIdeal.ramificationIdx (𝓞 H') = p ^ k)
    (f : S →₀ ℤ)
    (hf_anti : ∀ w : S, f ⟨star w.1, (hS_star w.1).1 w.2⟩ = - f w)
    (hmem : let T := placesAboveSet H' H T'
      let N := Nat.card (New.IdeleRayClassGroup H ∅ T)
      let m := N / p ^ (N.factorization p)
      (Additive.toMul (divToIdeleRay S T f)) ^ m ∈ (ideleRayExtend H' H T').range) :
    ∀ w : S, ((w.1.asIdeal.ramificationIdx (𝓞 H') : ℕ) : ℤ) ∣ f w := by
  let T := placesAboveSet H' H T'
  have _ : Finite (New.IdeleRayClassGroup H ∅ T) :=
    New.finite_ideleRayClassGroup (placesAboveSet_finite H' H hT')
  let N := Nat.card (New.IdeleRayClassGroup H ∅ T)
  let m := N / p ^ (N.factorization p)
  have hm_cop : Nat.Coprime p m := Nat.coprime_ordCompl Fact.out Nat.card_pos.ne'
  have h2_cop : Nat.Coprime 2 p :=
    (Nat.prime_two.coprime_iff_not_dvd).2 fun hdvd ↦
      hp (((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).1 hdvd).symm)
  -- Apply `ramificationIdx_dvd_of_divToIdeleRay_mem_extend` to `m • f`!
  have hmf_mem : Additive.toMul (divToIdeleRay S T ((m : ℤ) • f)) ∈ (ideleRayExtend H' H T').range := by
    rw [map_zsmul, toMul_zsmul, zpow_natCast]
    exact hmem
  have hmf_anti : ∀ w : S, ((m : ℤ) • f) ⟨star w.1, (hS_star w.1).1 w.2⟩ = -((m : ℤ) • f) w := by
    intro w
    simp [Finsupp.smul_apply, hf_anti w]
  have hdvd_2m := ramificationIdx_dvd_of_divToIdeleRay_mem_extend hT'_star hS_star hDisj hS_fix
    hsmooth ((m : ℤ) • f) hmf_anti hmf_mem
  intro w
  obtain ⟨k, hk⟩ := he_pow w
  have hw := hdvd_2m w
  simp only [Finsupp.smul_apply, zsmul_eq_mul] at hw
  have hw' : ((w.1.asIdeal.ramificationIdx (𝓞 H') : ℕ) : ℤ) ∣ ((2 * m : ℕ) : ℤ) * f w := by
    simpa [Nat.cast_mul, mul_assoc] using hw
  have hcop_e : IsCoprime ((w.1.asIdeal.ramificationIdx (𝓞 H') : ℕ) : ℤ) ((2 * m : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast, hk]
    exact (h2_cop.symm.mul_right hm_cop).pow_left k
  exact hcop_e.dvd_of_dvd_mul_left hw'

end RamificationCancellation

end New.BrumerStark
