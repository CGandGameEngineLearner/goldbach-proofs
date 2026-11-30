import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.Countable
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.AlgebraicCard

/-! # Number-field descent of a complex moduli point from its conjugates

A point on a locally finite-type scheme over a number field descends to a
finite extension if its conjugates under complex field automorphisms form a
countable set. The proof in affine coordinates uses the release's
transcendence-basis extension and finite-generation arguments, ported here
for standalone use with the moduli scheme of a marked CM abelian variety.
-/

noncomputable section

namespace ERH.CMReduction

open AlgebraicGeometry CategoryTheory Polynomial IntermediateField

private abbrev specMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)

section
variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
private theorem exists_ringEquiv_extend_of_isTranscendenceBasis
    {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Algebra F₁ Ω] [Algebra F₂ Ω]
    (e : F₁ ≃+* F₂) {ι κ : Type*} {v₁ : ι → Ω} {v₂ : κ → Ω}
    (h₁ : IsTranscendenceBasis F₁ v₁) (h₂ : IsTranscendenceBasis F₂ v₂) (φ : ι ≃ κ) :
    ∃ σ : Ω ≃+* Ω, (∀ a : F₁, σ (algebraMap F₁ Ω a) = algebraMap F₂ Ω (e a)) ∧
      ∀ i, σ (v₁ i) = v₂ (φ i) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v₁ h₁
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v₂ h₂
  let e' : Algebra.adjoin F₁ (Set.range v₁) ≃+* Algebra.adjoin F₂ (Set.range v₂) :=
    h₁.1.aevalEquiv.symm.toRingEquiv.trans <| (MvPolynomial.mapEquiv ι e).trans <|
      (MvPolynomial.renameEquiv F₂ φ).toRingEquiv.trans h₂.1.aevalEquiv.toRingEquiv
  have key : ∀ p : MvPolynomial ι F₁,
      IsAlgClosure.equivOfEquiv Ω Ω e' (MvPolynomial.aeval v₁ p) =
        MvPolynomial.aeval v₂ (MvPolynomial.rename φ (MvPolynomial.map (e : F₁ →+* F₂) p)) := by
    intro p
    rw [← h₁.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap,
      ← h₂.1.algebraMap_aevalEquiv]
    congr 1
    simp [e']
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e', fun a => ?_, fun i => ?_⟩
  · simpa using key (MvPolynomial.C a)
  · simpa using key (MvPolynomial.X i)

variable {F : Type*} [Field F] [Algebra F Ω]
private theorem exists_algEquiv_apply_eq_of_transcendental {x y : Ω} (hx : Transcendental F x)
    (hy : Transcendental F y) : ∃ σ : Ω ≃ₐ[F] Ω, σ x = y := by
  classical
  have ind : ∀ z : Ω, Transcendental F z → AlgebraicIndepOn F id ({z} : Set Ω) := fun z hz =>
    (algebraicIndependent_singleton_iff (⟨z, rfl⟩ : ({z} : Set Ω))).mpr hz
  obtain ⟨t₁, hxt, ht₁⟩ := exists_isTranscendenceBasis_superset (ind x hx)
  obtain ⟨t₂, hyt, ht₂⟩ := exists_isTranscendenceBasis_superset (ind y hy)
  have hx₁ : x ∈ t₁ := Set.singleton_subset_iff.mp hxt
  have hy₂ : y ∈ t₂ := Set.singleton_subset_iff.mp hyt
  obtain ⟨f⟩ := Cardinal.eq.1 (ht₁.cardinalMk_eq_trdeg.trans ht₂.cardinalMk_eq_trdeg.symm)
  let φ : t₁ ≃ t₂ := f.trans (Equiv.swap (f ⟨x, hx₁⟩) ⟨y, hy₂⟩)
  obtain ⟨σ, hσF, hσv⟩ :=
    exists_ringEquiv_extend_of_isTranscendenceBasis (RingEquiv.refl F) ht₁ ht₂ φ
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) fun a => hσF a, ?_⟩
  have := hσv ⟨x, hx₁⟩
  simp only [φ, Equiv.trans_apply, Equiv.swap_apply_left] at this
  exact this

end

/-- A finite type algebra map with algebraic image factors over one number field. -/
theorem exists_numberField_factor (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k]
    {k₀ A : Type} [Field k₀] [CommRing A] (j : k₀ →+* k) (α : k₀ →+* A) (hα : α.FiniteType)
    (ψ : A →+* ℂ) (hψ : ∀ a, ψ (α a) = (j a : ℂ)) (halg : ∀ c, IsAlgebraic k (ψ c)) :
    ∃ (K₁ : IntermediateField ℚ ℂ) (hk : k ≤ K₁) (ψ₁ : A →+* K₁), FiniteDimensional ℚ K₁ ∧
      ψ₁.comp α = (IntermediateField.inclusion hk).toRingHom.comp j ∧
      (algebraMap K₁ ℂ).comp ψ₁ = ψ := by
  let :=  α.toAlgebra
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (self := hα)
  have : Finite (ψ '' (t : Set A)) := (t.finite_toSet.image _).to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (ψ '' (t : Set A))) := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨x, -, rfl⟩
    exact ((halg x).restrictScalars ℚ).isIntegral
  let K₁ : IntermediateField ℚ ℂ := k ⊔ IntermediateField.adjoin ℚ (ψ '' (t : Set A))
  have hk : k ≤ K₁ := le_sup_left
  have hmem : ∀ x, ψ x ∈ K₁ := by
    intro x
    have hx : x ∈ Algebra.adjoin k₀ (t : Set A) := ht ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      exact (le_sup_right : _ ≤ K₁) (IntermediateField.subset_adjoin ℚ _ ⟨x, hx, rfl⟩)
    | algebraMap r =>
      change ψ (α r) ∈ K₁
      rw [hψ]; exact hk (j r).2
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine ⟨K₁, hk, ψ.codRestrict K₁ hmem, IntermediateField.finiteDimensional_sup _ _, ?_, ?_⟩
  · ext a
    exact hψ a
  · rfl

/-- In a countable base field, a transcendental complex number has uncountably
many conjugates: every transcendental number lies in its orbit. -/
theorem algebraic_of_countable_orbit (k : Type) [Field k] [Algebra k ℂ] [Countable k]
    (x : ℂ) (h : (Set.range fun σ : ℂ ≃ₐ[k] ℂ ↦ σ x).Countable) : IsAlgebraic k x := by
  by_contra hx
  have cover : Set.univ ⊆ {z : ℂ | IsAlgebraic k z} ∪ Set.range (fun σ : ℂ ≃ₐ[k] ℂ ↦ σ x) := by
    intro y _
    by_cases hy : IsAlgebraic k y
    · exact Or.inl hy
    · exact Or.inr (exists_algEquiv_apply_eq_of_transcendental hx hy)
  let _ : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact Set.not_countable_univ (((Algebraic.countable k ℂ).union h).mono cover)

/-- A complex point of a locally finite-type scheme with countable orbit
over a number field factors through one finite extension inside ℂ.
Only automorphisms of ℂ enter the test, so the ring action of a CM fibre
transports to every point used by this criterion. -/
theorem exists_numberField_point_of_countable_orbit
    (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] {X : Scheme.{0}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (y : Spec (.of ℂ) ⟶ X)
    (hy : y ≫ s = specMap (algebraMap k ℂ))
    (cnt : (Set.range fun σ : ℂ ≃ₐ[k] ℂ ↦ specMap σ.toRingEquiv.toRingHom ≫ y).Countable) :
    ∃ (K : IntermediateField ℚ ℂ) (hk : k ≤ K) (q : Spec (.of K) ⟶ X),
      FiniteDimensional ℚ K ∧ q ≫ s = specMap (IntermediateField.inclusion hk).toRingHom ∧
      specMap (algebraMap K ℂ) ≫ q = y := by
  have comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (g : A →+* B) (f : B →+* C) :
      specMap f ≫ specMap g = specMap (f.comp g) := (Spec.map_comp _ _).symm
  obtain ⟨_,⟨U,hU,rfl⟩,hx,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (y (IsLocalRing.closedPoint ℂ))) isOpen_univ
  let A := Γ(X, U)
  let i : Spec (.of A) ⟶ X := hU.fromSpec
  have : IsOpenImmersion i := hU.isOpenImmersion_fromSpec
  have range_y : Set.range y ⊆ Set.range i := by
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact hU.range_fromSpec.ge hx
  obtain ⟨ψ,hψ⟩ : ∃ ψ : A →+* ℂ, specMap ψ ≫ i = y := by
    obtain ⟨φ,hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift i y range_y)
    exact ⟨φ.hom, (congrArg (· ≫ i) hφ).trans (IsOpenImmersion.lift_fac _ _ _)⟩
  obtain ⟨α,hα⟩ : ∃ α : k →+* A, specMap α = i ≫ s := by
    obtain ⟨α,h⟩ := Spec.map_surjective (i ≫ s)
    exact ⟨α.hom,h⟩
  have finiteType : α.FiniteType := by
    have : LocallyOfFiniteType (specMap α) := by rw [hα]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  have faithful {B C : Type} [CommRing B] [CommRing C] {f g : B →+* C} (h : specMap f = specMap g) :
      f = g := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have commutes : ψ.comp α = algebraMap k ℂ := faithful (by rw [← comp, hα, ← Category.assoc, hψ, hy])
  have coordinateOrbits : (Set.range fun σ : ℂ ≃ₐ[k] ℂ ↦ σ.toRingEquiv.toRingHom.comp ψ).Countable := by
    refine (cnt.preimage_of_injOn (f := fun f : A →+* ℂ ↦ specMap f ≫ i)
      (fun _ _ _ _ h ↦ faithful ((cancel_mono i).mp h))).mono ?_
    rintro _ ⟨σ,rfl⟩
    exact ⟨σ, by dsimp only; rw [← comp, Category.assoc, hψ]⟩
  let _ : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
  obtain ⟨K,hk,ψ₀,fin,base,eqn⟩ := exists_numberField_factor k (RingHom.id k) α finiteType ψ
    (RingHom.congr_fun commutes) (fun x ↦ algebraic_of_countable_orbit k (ψ x) (by
      exact (coordinateOrbits.image (fun f : A →+* ℂ ↦ f x)).mono (by
        rintro _ ⟨σ,rfl⟩
        exact ⟨_, ⟨σ,rfl⟩, rfl⟩)))
  refine ⟨K,hk,specMap ψ₀ ≫ i,fin,?_,?_⟩
  · rw [Category.assoc, ← hα, comp, base, RingHom.comp_id]
  · rw [← Category.assoc, comp, eqn, hψ]

end ERH.CMReduction
