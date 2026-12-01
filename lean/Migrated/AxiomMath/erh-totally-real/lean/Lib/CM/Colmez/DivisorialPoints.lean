import Lib.CM.Colmez.GenericFibreLieLattice
import Lib.General.Algebra.RegularLocal.RegularSmooth
import Lib.General.Algebra.RegularLocal.RegularUFD

/-!
# A smooth group scheme over `Spec 𝓞 K` has divisorial points above every prime

Let `A` be a commutative group scheme over `Spec 𝓞 K`, smooth over the base. For a maximal ideal
`𝔭` of `𝓞 K` let `ξ` be a point of the fibre of `A` over `𝔭` with no proper generization in that
fibre (a generic point of a component of the fibre; the fibre is not empty because of the zero
section). Then the local ring `R'` of `A` at `ξ` is a discrete valuation ring: it is a regular
local ring, hence a unique factorisation domain (erh-32's `New.RegularLocal`), and a prime factor
`ϖ` of a nonzero element of `𝔭` generates a prime ideal of `R'` lying over `𝔭`, which is the
maximal ideal because `ξ` has no proper generization in the fibre. The tautological point
`Spec R' ⟶ A` is a divisorial point above `𝔭` (`New.Arakelov.IsDivisorialPoint`):

* `𝓞 K → R'` is injective because `A` is flat over `𝓞 K`;
* exactly the elements outside `𝔭` become units because `ξ` lies over `𝔭`;
* a point with values in `R'[ε]` that reduces to it factors through it, because a morphism from
  the spectrum of a local ring factors through the local ring at the image of the closed point
  (`exists_factor_fromSpecStalk`).

This is `hasDivisorialPoints_of_smooth`; with `GenericFibreLieLattice.lean` it shows that two
proper smooth integral models with the same generic fibre have the same Lie lattice
(`map_genTangentEquiv_lieLattice_of_smooth`).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField IsLocalRing
open scoped Topology

/-- **A point of a closed set with no proper generization in it.** In a quasi-sober `T₀` space
every nonempty closed set `F` has a point `ξ` such that the only point of `F` specialising to
`ξ` is `ξ`: the generic point of an irreducible component of `F`. -/
lemma exists_forall_specializes_eq {X : Type*} [TopologicalSpace X] [QuasiSober X] [T0Space X]
    {F : Set X} (hF : IsClosed F) {o : X} (ho : o ∈ F) :
    ∃ ξ ∈ F, ∀ η ∈ F, η ⤳ ξ → η = ξ := by
  obtain ⟨Z₀, hZ₀, hoZ, hmax⟩ :=
    exists_preirreducible ({⟨o, ho⟩} : Set F) isPreirreducible_singleton
  have hZirr : IsIrreducible (closure (Subtype.val '' Z₀)) :=
    IsIrreducible.closure ⟨⟨o, ⟨o, ho⟩, hoZ rfl, rfl⟩,
      hZ₀.image _ continuous_subtype_val.continuousOn⟩
  have hZF : closure (Subtype.val '' Z₀) ⊆ F :=
    closure_minimal (by rintro _ ⟨a, -, rfl⟩; exact a.2) hF
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hZirr isClosed_closure
  refine ⟨ξ, hZF hξ.mem, fun η hη hηξ ↦ ?_⟩
  have hZT : closure (Subtype.val '' Z₀) ⊆ closure {η} := by
    rw [← hξ.def]
    exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hηξ))
      isClosed_closure
  have hTF : closure {η} ⊆ F := closure_minimal (Set.singleton_subset_iff.2 hη) hF
  have hT₀ : IsPreirreducible (Subtype.val ⁻¹' closure {η} : Set F) := by
    rintro u v hu hv ⟨a, haT, hau⟩ ⟨b, hbT, hbv⟩
    obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.1 hu
    obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.1 hv
    obtain ⟨c, hcT, hcu, hcv⟩ := (isIrreducible_singleton (x := η)).closure.2 u' v' hu' hv'
      ⟨a, haT, hau⟩ ⟨b, hbT, hbv⟩
    exact ⟨⟨c, hTF hcT⟩, hcT, hcu, hcv⟩
  have h_eq : (Subtype.val ⁻¹' closure {η} : Set F) = Z₀ :=
    hmax _ hT₀ fun a ha ↦ hZT (subset_closure ⟨a, ha, rfl⟩)
  have hηZ₀ : (⟨η, hη⟩ : F) ∈ Z₀ := by
    rw [← h_eq]
    exact subset_closure rfl
  have hηZ : η ∈ closure (Subtype.val '' Z₀) := subset_closure ⟨⟨η, hη⟩, hηZ₀, rfl⟩
  rw [← hξ.def] at hηZ
  exact (hηξ.antisymm (specializes_iff_mem_closure.2 hηZ)).eq

/-- The dual numbers over a local ring are a local ring. -/
lemma isLocalRing_dualNumber (R : Type*) [CommRing R] [IsLocalRing R] :
    IsLocalRing (TrivSqZeroExt R R) := by
  have : Nontrivial (TrivSqZeroExt R R) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg TrivSqZeroExt.fst h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self a.fst

/-- **A point over the dual numbers of a local ring of a scheme that reduces to the tautological
point factors through it.** Let `ξ` be a point of the scheme `X` with local ring `R`. A morphism
`s : Spec R[ε] ⟶ X` whose reduction modulo `ε` is the canonical morphism `Spec R ⟶ X` is this
morphism composed with `Spec ρ`, for a ring homomorphism `ρ : R → R[ε]` that reduces to the
identity. -/
lemma exists_factor_fromSpecStalk {X : Scheme.{0}} (ξ : X)
    (s : Spec (of (TrivSqZeroExt (X.presheaf.stalk ξ) (X.presheaf.stalk ξ))) ⟶ X)
    (hs : Spec.map (dualFst (X.presheaf.stalk ξ)) ≫ s = X.fromSpecStalk ξ) :
    ∃ ρ : (X.presheaf.stalk ξ) →+* TrivSqZeroExt (X.presheaf.stalk ξ) (X.presheaf.stalk ξ),
      Spec.map (ofHom ρ) ≫ X.fromSpecStalk ξ = s ∧
      (fstHom (X.presheaf.stalk ξ) (X.presheaf.stalk ξ) (X.presheaf.stalk ξ)).toRingHom.comp ρ =
        RingHom.id (X.presheaf.stalk ξ) := by
  have : IsLocalRing (TrivSqZeroExt (X.presheaf.stalk ξ) (X.presheaf.stalk ξ)) :=
    isLocalRing_dualNumber _
  have : IsLocalHom (dualFst (X.presheaf.stalk ξ)).hom :=
    ⟨fun a h ↦ TrivSqZeroExt.isUnit_iff_isUnit_fst.2 h⟩
  have hcl : s (closedPoint (TrivSqZeroExt (X.presheaf.stalk ξ) (X.presheaf.stalk ξ))) = ξ := by
    have h1 : Spec.map (dualFst (X.presheaf.stalk ξ)) (closedPoint (X.presheaf.stalk ξ)) =
        closedPoint (TrivSqZeroExt (X.presheaf.stalk ξ) (X.presheaf.stalk ξ)) := Spec_closedPoint
    rw [← h1]
    change (Spec.map (dualFst (X.presheaf.stalk ξ)) ≫ s) (closedPoint (X.presheaf.stalk ξ)) = ξ
    rw [hs, Scheme.fromSpecStalk_closedPoint]
  have hspec : s (closedPoint (TrivSqZeroExt (X.presheaf.stalk ξ) (X.presheaf.stalk ξ))) ⤳ ξ :=
    specializes_of_eq hcl
  let ρc : X.presheaf.stalk ξ ⟶ of (TrivSqZeroExt (X.presheaf.stalk ξ) (X.presheaf.stalk ξ)) :=
    X.presheaf.stalkSpecializes hspec ≫ Scheme.stalkClosedPointTo s
  have hρ : Spec.map ρc ≫ X.fromSpecStalk ξ = s := by
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  refine ⟨ρc.hom, hρ, ?_⟩
  have h2 : Spec.map (ρc ≫ dualFst (X.presheaf.stalk ξ)) ≫ X.fromSpecStalk ξ =
      Spec.map (𝟙 (X.presheaf.stalk ξ)) ≫ X.fromSpecStalk ξ := by
    rw [Spec.map_comp, Category.assoc, hρ, hs, Spec.map_id, Category.id_comp]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).1 h2))

/-- The canonical morphism from the spectrum of a local ring of a scheme is flat. -/
lemma flat_fromSpecStalk {X : Scheme.{0}} (ξ : X) : Flat (X.fromSpecStalk ξ) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ξ) isOpen_univ
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  have : Flat (Spec.map (X.presheaf.germ U ξ hxU)) := by
    rw [Flat.SpecMap_iff]
    let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨ξ, hxU⟩
    have hloc : IsLocalization.AtPrime (X.presheaf.stalk ξ)
        (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal := hU.isLocalization_stalk ⟨ξ, hxU⟩
    exact IsLocalization.flat _ (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal.primeCompl
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : Flat hU.fromSpec := inferInstance
  exact Flat.comp _ _

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]

/-- **A smooth commutative group scheme over `Spec 𝓞 K` has a divisorial point, with values in a
discrete valuation ring, above every maximal ideal.** -/
theorem hasDivisorialPoints_of_smooth [Smooth A.hom] : HasDivisorialPoints A := by
  intro 𝔭 h𝔭
  have := h𝔭.isPrime
  have h𝔭0 : 𝔭 ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h𝔭 (RingOfIntegers.not_isField K)
  let P : Spec (of (𝓞 K)) := (⟨𝔭, inferInstance⟩ : PrimeSpectrum (𝓞 K))
  -- a point of the fibre over `𝔭` with no proper generization in the fibre
  have hFc : IsClosed (A.hom ⁻¹' {P}) :=
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 h𝔭).preimage A.hom.continuous
  have ho : zeroSection A P ∈ A.hom ⁻¹' {P} := by
    have h1 : zeroSection A ≫ A.hom = 𝟙 _ :=
      Over.w (0 : Over.mk (𝟙 (Spec (of (𝓞 K)))) ⟶ A)
    change A.hom (zeroSection A P) = P
    exact congrArg (fun f : Spec (of (𝓞 K)) ⟶ Spec (of (𝓞 K)) ↦ f P) h1
  obtain ⟨ξ, hξF, hξmin⟩ := exists_forall_specializes_eq hFc ho
  -- its local ring
  have hreg : IsRegularLocalRing (A.left.presheaf.stalk ξ) :=
    RegularLocal.isRegularLocalRing_stalk_of_smooth A.hom ξ
  have : IsDomain (A.left.presheaf.stalk ξ) := RegularLocal.IsRegularLocalRing.isDomain
  have : UniqueFactorizationMonoid (A.left.presheaf.stalk ξ) :=
    RegularLocal.IsRegularLocalRing.uniqueFactorizationMonoid _
  let x : Spec (of (A.left.presheaf.stalk ξ)) ⟶ A.left := A.left.fromSpecStalk ξ
  let ρ₀ : 𝓞 K →+* A.left.presheaf.stalk ξ := (Spec.preimage (x ≫ A.hom)).hom
  have hw : x ≫ A.hom = Spec.map (ofHom ρ₀) := (Spec.map_preimage _).symm
  -- `ξ` lies over `𝔭`
  have hcomap : Ideal.comap ρ₀ (maximalIdeal (A.left.presheaf.stalk ξ)) = 𝔭 := by
    have h1 : (x ≫ A.hom) (closedPoint (A.left.presheaf.stalk ξ)) = P := by
      change A.hom (A.left.fromSpecStalk ξ (closedPoint (A.left.presheaf.stalk ξ))) = P
      rw [Scheme.fromSpecStalk_closedPoint]
      exact hξF
    rw [hw] at h1
    exact congrArg PrimeSpectrum.asIdeal h1
  have h_unit (a : 𝓞 K) : IsUnit (ρ₀ a) ↔ a ∉ 𝔭 := by
    rw [← hcomap, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_not]
  -- `𝓞 K → R'` is injective: `A` is flat
  have h_inj : Function.Injective ρ₀ := by
    have : Flat x := flat_fromSpecStalk ξ
    have h1 : Flat (Spec.map (ofHom ρ₀)) := hw ▸ inferInstance
    rw [Flat.SpecMap_iff] at h1
    algebraize [ρ₀]
    have : Module.Flat (𝓞 K) (A.left.presheaf.stalk ξ) := h1
    exact FaithfulSMul.algebraMap_injective (𝓞 K) (A.left.presheaf.stalk ξ)
  -- a prime of `R'` that contains a nonzero element of `𝔭` is the maximal ideal
  obtain ⟨π, hπ𝔭, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔭0
  have h_prime (𝔮 : Ideal (A.left.presheaf.stalk ξ)) [𝔮.IsPrime] (hπ𝔮 : ρ₀ π ∈ 𝔮) :
      𝔮 = maximalIdeal (A.left.presheaf.stalk ξ) := by
    let Q : Spec (of (A.left.presheaf.stalk ξ)) :=
      (⟨𝔮, inferInstance⟩ : PrimeSpectrum (A.left.presheaf.stalk ξ))
    have h1 : x Q ⤳ ξ := by
      have h2 : Q ⤳ closedPoint (A.left.presheaf.stalk ξ) := specializes_closedPoint _
      have h3 := h2.map x.continuous
      rwa [Scheme.fromSpecStalk_closedPoint] at h3
    have h4 : Ideal.comap ρ₀ 𝔮 = 𝔭 := by
      have h5 : (Ideal.comap ρ₀ 𝔮).IsMaximal :=
        Ideal.IsPrime.isMaximal inferInstance fun h ↦ hπ0 (by
          have h6 : π ∈ Ideal.comap ρ₀ 𝔮 := hπ𝔮
          rwa [h, Ideal.mem_bot] at h6)
      refine h5.eq_of_le h𝔭.ne_top ?_
      rw [← hcomap]
      exact Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
    have h7 : A.hom (x Q) = P :=
      (congrArg (fun f : Spec (of (A.left.presheaf.stalk ξ)) ⟶ Spec (of (𝓞 K)) ↦ f Q) hw).trans
        (PrimeSpectrum.ext h4)
    have h8 : x Q = x (closedPoint (A.left.presheaf.stalk ξ)) := by
      rw [Scheme.fromSpecStalk_closedPoint]
      exact hξmin _ h7 h1
    exact congrArg PrimeSpectrum.asIdeal (x.isEmbedding.injective h8)
  -- the maximal ideal is generated by a prime element, and `R'` is a discrete valuation ring
  have hπu : ¬IsUnit (ρ₀ π) := fun h ↦ (h_unit π).1 h hπ𝔭
  obtain ⟨ϖ, hϖ, hϖπ⟩ := WfDvdMonoid.exists_irreducible_factor hπu
    ((map_ne_zero_iff ρ₀ h_inj).2 hπ0)
  have hϖp : Prime ϖ := UniqueFactorizationMonoid.irreducible_iff_prime.1 hϖ
  have : (Ideal.span {ϖ}).IsPrime := (Ideal.span_singleton_prime hϖp.ne_zero).2 hϖp
  have h_max : Ideal.span {ϖ} = maximalIdeal (A.left.presheaf.stalk ξ) :=
    h_prime _ (Ideal.mem_span_singleton.2 hϖπ)
  have h_assoc (q : A.left.presheaf.stalk ξ) (hq : Irreducible q) : Associated ϖ q := by
    have h1 : q ∈ maximalIdeal (A.left.presheaf.stalk ξ) := hq.not_isUnit
    rw [← h_max, Ideal.mem_span_singleton] at h1
    exact hϖ.associated_of_dvd hq h1
  have hdvr : IsDiscreteValuationRing (A.left.presheaf.stalk ξ) :=
    IsDiscreteValuationRing.of_ufd_of_unique_irreducible ⟨ϖ, hϖ⟩
      fun p q hp hq ↦ (h_assoc p hp).symm.trans (h_assoc q hq)
  exact ⟨A.left.presheaf.stalk ξ, inferInstance, inferInstance, inferInstance, x, ρ₀,
    ⟨hw, h_inj, h_unit, exists_factor_fromSpecStalk ξ⟩⟩

variable {B : Over (Spec (of (𝓞 K)))} [AddObj B]
  {X : Over (Spec (of K))} [AddObj X] {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  [ModuleObj O X] {p : (Over.map (genericBase K)).obj X ⟶ A}
  {q : (Over.map (genericBase K)).obj X ⟶ B}
  (hp : IsGroupBaseChange (R := O) (genericBase K) p)
  (hq : IsGroupBaseChange (R := O) (genericBase K) q)
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')}
  {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}

/-- **Two proper smooth commutative group schemes over `Spec 𝓞 K` with the same generic fibre
have the same Lie lattice.** In charts `z` of `A` and `z'` of `B` at the origins of the generic
fibres, the tangent map of the correspondence through the common generic fibre sends the Lie
lattice of `A` onto the Lie lattice of `B`. No extension of the isomorphism of the generic
fibres to the integral models is used. -/
theorem map_genTangentEquiv_lieLattice_of_smooth [UniversallyClosed A.hom]
    [UniversallyClosed B.hom] {n n' : ℕ} (hsmA : SmoothOfRelativeDimension n A.hom)
    (hsmB : SmoothOfRelativeDimension n' B.hom)
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m') :
    (lieLattice A z).map
        ((genTangentEquiv hp hq hz hz' (genDualBase_eq K) :
          (ι → K) →ₗ[K] (ι' → K)).restrictScalars (𝓞 K)) = lieLattice B z' := by
  have : Smooth A.hom := hsmA.smooth
  have : Smooth B.hom := hsmB.smooth
  exact map_genTangentEquiv_lieLattice hp hq hasDivisorialPoints_of_smooth
    hasDivisorialPoints_of_smooth hsmA hsmB hz hz'

end New.Arakelov
