import New.Reduction.Data.PrincipalRayGenerator

/-! # Complete splitting in the fixed-base ray field at a rational modulus -/

noncomputable section

open scoped Classical Topology nonZeroDivisors
open NumberField Subgroup IntermediateField Valued

namespace New

/-- A field automorphism permutes the local congruence conditions for a
rational ray modulus and preserves unit valuations at every finite place. -/
private theorem finiteRayUnits_map_equiv {B : Type} [Field B] [NumberField B]
    (e : B ≃+* B) {q : ℕ} {a : (𝔸f B)ˣ} (ha : a ∈ finiteRayUnits B q) :
    a.map (adeleMap e.toRingHom) ∈ finiteRayUnits B q := by
  intro w
  let v := w.comap e.toRingHom
  have hv := v_locMap_eq_of_surjective e.toRingHom (u := v) (w := w) rfl e.surjective
  change Valued.v (adeleMap e.toRingHom a.val w) = 1 ∧
    Valued.v (adeleMap e.toRingHom a.val w - 1) ≤ Valued.v (q : LocField w)
  rw [adeleMap_apply e.toRingHom (u := v) rfl, hv]
  have hdiff := hv (a.val v - 1)
  have hq := hv (q : LocField v)
  simp only [map_sub, map_one, map_natCast] at hdiff hq
  rw [hdiff, hq]
  exact ha v

/-- For a rational ray modulus the ray field of a Galois base is itself
Galois over the rationals. Conjugation carries the Artin symbol of a ray
idele to the symbol of the idele transported under the base automorphism. -/
instance localRayFixedField_isGalois (B : Type) [Field B] [NumberField B]
    [IsGalois ℚ B] [Algebra B Ω] (q : ℕ) [NeZero q] :
    IsGalois ℚ (localRayFixedField B q) where
  to_normal := by
    change Normal ℚ ((localRayFixedField B q).restrictScalars ℚ)
    apply normal_iff_forall_map_le'.mpr
    rintro σ _ ⟨x, hx, rfl⟩ ⟨g, hg⟩
    let e := σ.restrictNormal B
    let k : Gal(Ω/B) :=
      { (σ.toRingEquiv.trans g.toRingEquiv).trans σ.symm.toRingEquiv with
        commutes' := fun b ↦ by
          change σ.symm (g (σ (algebraMap B Ω b))) = algebraMap B Ω b
          rw [← σ.restrictNormal_commutes B b, g.commutes, σ.restrictNormal_commutes,
            σ.symm_apply_apply] }
    have hk : k ∈ (Subgroup.closure (localRayArtinLifts B q)).topologicalClosure := by
      rw [localRaySubgroup_eq_artin_preimage B (NeZero.ne q)] at hg ⊢
      obtain ⟨a, ha, he⟩ := hg
      let b : (𝔸f B)ˣ := a.map (adeleMap e.symm.toRingHom).toMonoidHom
      refine ⟨b, finiteRayUnits_map_equiv e.symm.toRingEquiv ha, ?_⟩
      let alg : Algebra B B := e.toRingHom.toAlgebra
      have hincl : finAdeleIncl B B b.val = a.val := by
        change adeleMap e.toRingHom (adeleMap e.symm.toRingHom a.val) = a.val
        rw [adeleMap_adeleMap, show e.toRingHom.comp e.symm.toRingHom = RingHom.id B by
          ext y; exact e.apply_symm_apply y, adeleMap_id]
      have hnorm : a.map (adeleNorm B B) = b := by
        rw [Units.ext_iff, Units.coe_map, ← hincl, adeleNorm_finAdeleIncl,
          Module.finrank_of_bijective_algebraMap e.bijective, pow_one]
      rw [← hnorm]
      exact artinMap_map_adeleNorm (g' := g) he σ.toRingHom
        (fun z ↦ (σ.restrictNormal_commutes B z).symm)
        (fun z ↦ σ.apply_symm_apply _)
    exact σ.symm_apply_eq.mp (hx ⟨k, hk⟩)

open Polynomial in
/-- Adjoining roots of unity to a finite Galois number field gives a Galois
extension of the rationals, including when ramification overlaps. -/
theorem isGalois_rat_cyclotomicField (H : Type) [Field H] [NumberField H] [IsGalois ℚ H]
    (m : ℕ) [NeZero m] : IsGalois ℚ (CyclotomicField m H) where
  to_normal := by
    let J := CyclotomicField m H
    obtain ⟨f, hf, hsplit⟩ : ∃ f : ℚ[X], f ≠ 0 ∧ IsSplittingField ℚ H f := by
      obtain ⟨f, h⟩ := Normal.exists_isSplittingField ℚ H
      rcases eq_or_ne f 0 with rfl | hf
      · exact ⟨1, one_ne_zero, ⟨by simp, by simpa using h.adjoin_rootSet'⟩⟩
      · exact ⟨f, hf, h⟩
    let g : ℚ[X] := X ^ m - 1
    have hg : g ≠ 0 := X_pow_sub_C_ne_zero (NeZero.pos m) 1
    have : IsSplittingField H J (g.map (algebraMap ℚ H)) := by
      simpa [g] using IsCyclotomicExtension.isSplittingField_X_pow_sub_one (n := m) H J
    have := IsSplittingField.mul (K := H) (L := J) f g hf hg
    exact Normal.of_isSplittingField (f * g)

/-- At a base place with a ray generator, the local uniformizer has Artin
symbol in the image of the finite ray units. The global principal idele has
trivial Artin symbol over the totally complex base. -/
private theorem rayGenerator_localArtin (B : Type) [Field B] [NumberField B] [IsTotallyComplex B]
    [Algebra B Ω] (q : ℕ) (v : FinPlace B) (β : 𝓞 B) (hβ : Ideal.span {β} = v.asIdeal)
    (hc : (q : 𝓞 B) ∣ β - 1) :
    ∃ u : (LocField v)ˣ, Valued.v u.val = WithZero.exp (-1) ∧
      artinAt Gal(Ω/B) v u ∈ (finiteRayUnits B q).map (artinMap Gal(Ω/B)) := by
  have hne : β ≠ 0 := by
    rintro rfl
    exact v.ne_bot (by simpa using hβ.symm)
  let x := Units.mk0 (β : B) (by exact_mod_cast hne)
  let u := ideleAt v (principalIdele x)
  refine ⟨u, ?_, ?_⟩
  · change Valued.v (algebraMap B (LocField v) (β : B)) = _
    rw [v_algebraMap_eq_valuation, v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hne,
      hβ, multiplicity_self (FiniteMultiplicity.of_prime_left v.prime v.ne_bot)]
    rfl
  let a := principalIdele x / locIdele v u
  have ha : a ∈ finiteRayUnits B q := by
    intro t
    change Valued.v (ideleAt t a).val = 1 ∧
      Valued.v ((ideleAt t a).val - 1) ≤ Valued.v (q : LocField t)
    dsimp only [a]
    rw [map_div]
    by_cases ht : t = v
    · subst t
      simp [u]
    rw [ideleAt_locIdele_of_ne ht, div_one]
    change Valued.v (algebraMap B (LocField t) (β : B)) = 1 ∧
      Valued.v (algebraMap B (LocField t) (β : B) - 1) ≤ Valued.v (q : LocField t)
    constructor
    · rw [v_algebraMap_eq_valuation]
      apply (t.valuation_eq_one_iff_notMem (K := B)).mpr
      intro h
      apply ht
      exact IsDedekindDomain.HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le t.isPrime.ne_top (hβ ▸ (Ideal.span_singleton_le_iff_mem _).mpr h)).symm
    · obtain ⟨b, hb⟩ := hc
      have hcomp := congrArg (algebraMap (𝓞 B) (LocField t)) hb
      simp only [map_sub, map_one, map_mul, map_natCast] at hcomp
      change Valued.v (algebraMap (𝓞 B) (LocField t) β - 1) ≤ _
      rw [hcomp, map_mul]
      apply mul_le_of_le_one_right'
      change Valued.v (algebraMap B (LocField t) (b : B)) ≤ 1
      rw [v_algebraMap_eq_valuation]
      exact t.valuation_le_one b
  refine ⟨a⁻¹, (finiteRayUnits B q).inv_mem ha, ?_⟩
  dsimp only [a]
  rw [map_inv, map_div, artinMap_principalIdele_eq_one_of_isTotallyPositive
    (Cohomology.isTotallyPositive_of_isTotallyComplex x.val), one_div, inv_inv, artinMap_locIdele]

/-- Over a totally complex number field, a rational prime away from the
modulus splits in the ray field if it splits in the base and every prime over
it has a generator congruent to one modulo the modulus. -/
theorem localRay_splitsCompletely_of_generators (B : Type) [Field B] [NumberField B]
    [IsTotallyComplex B] [Algebra B Ω] (q : ℕ) [NeZero q] {p : ℕ} (hp : p.Prime)
    (hB : SplitsCompletely B p) (hq : ¬p ∣ q)
    (generators : ∀ v : FinPlace B, (p : 𝓞 B) ∈ v.asIdeal →
      ∃ β : 𝓞 B, Ideal.span {β} = v.asIdeal ∧ (q : 𝓞 B) ∣ β - 1) :
    SplitsCompletely (localRayFixedField B q) p := by
  let Γ := Gal(Ω/B)
  let H := localRayFixedField B q
  let U := (Subgroup.closure (localRayArtinLifts B q)).topologicalClosure
  have hU : U.IsOpen := by
    have hop := (artinMap (K := B) Γ).isOpenMap_of_sigmaCompact (artinMap_surjective Γ) continuous_artinMap
    rw [show U = _ from localRaySubgroup_eq_artin_preimage B (NeZero.ne q)]
    exact (hop _ (finiteRayUnits_isOpen B (NeZero.ne q))).preimage QuotientGroup.continuous_mk
  have : Fact U.IsOpen := ⟨hU⟩
  have : Fact p.Prime := ⟨hp⟩
  intro w hpw
  let v := w.below B
  have hpv : (p : 𝓞 B) ∈ v.asIdeal := by
    change algebraMap (𝓞 B) (𝓞 H) (p : 𝓞 B) ∈ w.asIdeal
    simpa using hpw
  have hqv := v.isPrime.notMem_of_isCoprime_of_mem (hp.coprime_iff_not_dvd.mpr hq).cast hpv
  obtain ⟨β, hβ, hc⟩ := generators v hpv
  obtain ⟨u, hu, hArt⟩ := rayGenerator_localArtin B q v β hβ hc
  let A := placeOver w
  have hwA : IsPlaceOver A w := w.isPlaceOver_placeOver
  have hvA : IsPlaceOver A v := hwA.isPlaceOver_below
  obtain ⟨g, hg, hgArt⟩ := hvA.exists_isFrob_localArtin_eq_inv (Γ := Γ) hu
  have hdec : decompGroup Γ A ≤ U := by
    apply hvA.decompGroup_le hg hU
    · intro σ hσ
      obtain ⟨z, hz, he⟩ := hvA.exists_localArtin_eq_of_mem_inertiaGroup hσ
      apply (Subgroup.closure _).le_topologicalClosure
      apply Subgroup.subset_closure
      refine ⟨v, z, hz, ?_, hvA.artinAt_eq_of_localArtin_eq he⟩
      have hunit : Valued.v (q : LocField v) = 1 := by
        rw [← map_natCast (algebraMap B (LocField v)), v_algebraMap_eq_valuation]
        exact (v.valuation_eq_one_iff_notMem (K := B)).mpr hqv
      simpa [hunit, hz] using Valued.v.map_sub z.val 1
    · apply U.inv_mem_iff.mp
      rw [show U = _ from localRaySubgroup_eq_artin_preimage B (NeZero.ne q)]
      change (((g⁻¹).val : Γ) : TopologicalAbelianization Γ) ∈
        (finiteRayUnits B q).map (artinMap Γ)
      rw [← hvA.artinAt_eq_of_localArtin_eq (g := g⁻¹) hgArt]
      exact hArt
  have hef : U.relIndex (decompGroup Γ A) =
      w.asIdeal.ramificationIdx (𝓞 B) * w.asIdeal.inertiaDeg (𝓞 B) :=
    hvA.relIndex_decompGroup_eq U hwA
  rw [Subgroup.relIndex_eq_one.mpr hdec, eq_comm] at hef
  obtain ⟨he, hf⟩ := mul_eq_one.mp hef
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  constructor
  · change w.asIdeal.absNorm = p
    rw [← v.asIdeal.absNorm_pow_inertiaDeg w.asIdeal, hf, pow_one]
    exact hB.q_eq hpv
  · intro hsq
    have hle := (w.intValuation_le_pow_iff_mem (p : 𝓞 H) 2).mpr hsq
    have hv := v.valuation_liesOver H w (p : B)
    rw [he, pow_one] at hv
    have hval := hB.intValuation_natCast hpv
    rw [← v.valuation_of_algebraMap (K := B)] at hval
    rw [← w.valuation_of_algebraMap (K := H)] at hle
    simp only [map_natCast] at hv hval hle
    rw [← hv, hval, WithZero.exp_le_exp] at hle
    omega

end New
