import New.Reduction.Zeros.PrimeError

/-!
# Generators of ideals in the trivial ray class, and Galois transport

* `New.exists_generator_of_rayIdealClass_eq_one`, `New.rayIdealClass_eq_one_iff`: an integral ideal
  is in the trivial narrow ray class modulo `m` exactly when it has a totally positive generator
  congruent to one modulo `m`.
* `New.rayIdealClass_map_eq_one`: a field automorphism preserves the trivial ray class of a
  rational modulus.
* `New.forall_rayIdealClass_eq_one_of_exists`, `New.splitsCompletely_of_exists_degree_one`: in a
  Galois number field, the primes above a rational prime are all in the trivial ray class of a
  rational modulus (resp. all of degree one and unramified) as soon as one of them is.
-/

noncomputable section

namespace New

open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient NumberField
open scoped Pointwise

/-- The generating set of the ray principal ideal subgroup is already a subgroup. -/
theorem exists_isRayCongruent_of_mem_rayPrincipalIdealSubgroup {K : Type} [Field K] [NumberField K]
    (m : ClassFieldTheory.RayClassModulus K) {I : ClassFieldTheory.NumberFieldFractionalIdealGroup K}
    (hI : I ∈ ClassFieldTheory.rayPrincipalIdealSubgroup m) :
    ∃ x : Kˣ, ClassFieldTheory.IsRayCongruent m x ∧ toPrincipalIdeal (𝓞 K) K x = I := by
  refine Subgroup.closure_induction (p := fun I _ ↦ ∃ x : Kˣ,
    ClassFieldTheory.IsRayCongruent m x ∧ toPrincipalIdeal (𝓞 K) K x = I) ?_ ?_ ?_ ?_ hI
  · intro I hI
    exact hI
  · exact ⟨1, ClassFieldTheory.IsRayCongruent.one m, map_one _⟩
  · rintro _ _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, hx.mul hy, map_mul _ _ _⟩
  · rintro _ _ ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, hx.inv, map_inv _ _⟩

/-- C2. An ideal in the trivial ray class has a generator congruent to one modulo the modulus,
positive at every real embedding. (Converse of the package's `rayIdealClass_span`.) -/
theorem exists_generator_of_rayIdealClass_eq_one (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (I : Ideal (𝓞 K))
    (h : rayIdealClass K m hm I = some 1) :
    ∃ α : 𝓞 K, α ≠ 0 ∧ Ideal.span {α} = I ∧ α - 1 ∈ m ∧ ∀ φ : K →+* ℝ, 0 < φ (α : K) := by
  have hnone : ¬ (I = ⊥ ∨ I ⊔ m ≠ ⊤) := by
    rw [← rayIdealClass_eq_none_iff K m hm I, h]
    simp
  have hI : I ≠ ⊥ := fun hI ↦ hnone (Or.inl hI)
  have hc : I ⊔ m = ⊤ := not_not.mp fun hc ↦ hnone (Or.inr hc)
  rw [rayIdealClass_eq_some K m hm I hI hc] at h
  have h1 := (QuotientGroup.eq_one_iff _).mp (Option.some.inj h)
  have h2 : rayIdealFractionalIdeal K I hI ∈
      ClassFieldTheory.rayPrincipalIdealSubgroup (narrowIdealModulus K m hm) := h1
  obtain ⟨x, hx, hxI⟩ := exists_isRayCongruent_of_mem_rayPrincipalIdealSubgroup _ h2
  have hxI' : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (x : K) =
      (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    have := congrArg Units.val hxI
    simpa [coe_toPrincipalIdeal] using this
  have hxmem : (x : K) ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [← hxI']
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨α, -, hα⟩ := (FractionalIdeal.mem_coeIdeal _).mp hxmem
  have hαK : (α : K) ≠ 0 := by
    have : (α : K) = x := hα
    rw [this]
    exact x.ne_zero
  have hα0 : α ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mp hαK
  have hxα : x = Units.mk0 (α : K) hαK := Units.ext hα.symm
  rw [hxα] at hx
  obtain ⟨hcong, hpos⟩ := (integralNarrowRayCongruence K m hm α hαK).mp hx
  refine ⟨α, hα0, ?_, hcong, hpos⟩
  apply FractionalIdeal.coeIdeal_injective (K := K)
  change ((Ideal.span {α} : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = I
  rw [FractionalIdeal.coeIdeal_span_singleton, ← hxI']
  exact congrArg _ hα

/-- C2'. The trivial ray class is characterised by such a generator. -/
theorem rayIdealClass_eq_one_iff (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (I : Ideal (𝓞 K)) :
    rayIdealClass K m hm I = some 1 ↔
      ∃ α : 𝓞 K, α ≠ 0 ∧ Ideal.span {α} = I ∧ α - 1 ∈ m ∧ ∀ φ : K →+* ℝ, 0 < φ (α : K) := by
  refine ⟨exists_generator_of_rayIdealClass_eq_one K m hm I, ?_⟩
  rintro ⟨α, hα, rfl, hcong, hpos⟩
  exact rayIdealClass_span K m hm α hα hcong hpos

/-- C3a. A field automorphism preserves the trivial ray class of a rational modulus. -/
theorem rayIdealClass_map_eq_one (K : Type) [Field K] [NumberField K] (q : ℕ)
    (hq : Ideal.span {(q : 𝓞 K)} ≠ ⊥) (σ : K ≃ₐ[ℚ] K) (I : Ideal (𝓞 K))
    (h : rayIdealClass K (Ideal.span {(q : 𝓞 K)}) hq I = some 1) :
    rayIdealClass K (Ideal.span {(q : 𝓞 K)}) hq
      (I.map (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv)) = some 1 := by
  obtain ⟨α, hα, rfl, hcong, hpos⟩ := exists_generator_of_rayIdealClass_eq_one K _ hq I h
  set e : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv with he
  have hmap : (Ideal.span {α}).map e = Ideal.span {e α} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [hmap]
  refine rayIdealClass_span K _ hq (e α) (by simpa using hα) ?_ ?_
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hcong
    refine Ideal.mem_span_singleton'.mpr ⟨e c, ?_⟩
    have := congrArg e hc
    simpa using this
  · intro φ
    exact hpos (φ.comp (σ : K →+* K))

/-- The pointwise action of a field automorphism on ideals of the ring of integers is the map
along the induced ring automorphism. -/
theorem smul_ideal_eq_map_mapRingEquiv {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (I : Ideal (𝓞 K)) :
    σ • I = I.map (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv) :=
  rfl

/-- In a Galois number field, the Galois group acts transitively on the primes above a rational
prime. -/
theorem exists_map_eq_of_mem_finPlacesAbove (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) {v w : FinPlace K} (hv : (p : 𝓞 K) ∈ v.asIdeal)
    (hw : (p : 𝓞 K) ∈ w.asIdeal) :
    ∃ σ : K ≃ₐ[ℚ] K,
      v.asIdeal.map (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv) = w.asIdeal := by
  have := Fact.mk hp
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have key : ∀ u : FinPlace K, (p : 𝓞 K) ∈ u.asIdeal →
      u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    intro u hu
    refine ⟨hmax.eq_of_le (Ideal.comap_ne_top _ u.isPrime.ne_top) ?_⟩
    rw [Ideal.span_singleton_le_iff_mem, Ideal.under, Ideal.mem_comap]
    simpa using hu
  have := key v hv
  have := key w hw
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)})
    v.asIdeal w.asIdeal (K ≃ₐ[ℚ] K)
  exact ⟨σ, hσ⟩

/-- C3b. In a Galois number field, for a rational modulus, the primes above a rational prime are
all in the trivial ray class as soon as one of them is. -/
theorem forall_rayIdealClass_eq_one_of_exists (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (q : ℕ) (hq : Ideal.span {(q : 𝓞 K)} ≠ ⊥) {p : ℕ} (hp : p.Prime)
    (h : ∃ v ∈ finPlacesAbove K p,
      rayIdealClass K (Ideal.span {(q : 𝓞 K)}) hq v.asIdeal = some 1) :
    ∀ v ∈ finPlacesAbove K p,
      rayIdealClass K (Ideal.span {(q : 𝓞 K)}) hq v.asIdeal = some 1 := by
  obtain ⟨v, hv, hv1⟩ := h
  intro w hw
  obtain ⟨σ, hσ⟩ := exists_map_eq_of_mem_finPlacesAbove K hp
    ((mem_finPlacesAbove_iff hp).mp hv) ((mem_finPlacesAbove_iff hp).mp hw)
  rw [← hσ]
  exact rayIdealClass_map_eq_one K q hq σ v.asIdeal hv1

/-- C3c. In a Galois number field, if one prime above the rational prime `p` has norm `p` and is
unramified, then `p` splits completely. -/
theorem splitsCompletely_of_exists_degree_one (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime)
    (h : ∃ v : FinPlace K, (p : 𝓞 K) ∈ v.asIdeal ∧ v.q = p ∧ (p : 𝓞 K) ∉ v.asIdeal ^ 2) :
    SplitsCompletely K p := by
  obtain ⟨v, hv, hvq, hv2⟩ := h
  intro w hw
  obtain ⟨σ, hσ⟩ := exists_map_eq_of_mem_finPlacesAbove K hp hv hw
  set e : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv with he
  constructor
  · rw [← hvq, FinPlace.q, FinPlace.q, Ideal.absNorm_apply, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv v.asIdeal w.asIdeal e hσ.symm).toEquiv).symm
  · intro hmem
    apply hv2
    rw [← hσ, ← Ideal.map_pow, ← Ideal.comap_symm, Ideal.mem_comap] at hmem
    simpa using hmem

end New
