import Lib.Shimura.AbelianScheme.ArithmeticIsogenyQuotient
import Lib.Shimura.AbelianScheme.CMCompletedGoodOpen
import New.Derivatives.Vacuum.PhysicalCMPeriodKernel

/-! # The number-field fibre and a good integral open of the named CM variety -/

noncomputable section
open AlgebraicGeometry CategoryTheory New New.Space NumberField
namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The particular half-ideal abelian variety over the complex numbers is the
linear base change of a number-field abelian scheme with its full CM order. -/
theorem exists_cmVariety_numberField_fibre (P : Parameters k) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (.of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ p ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) X.hom := by
  obtain ⟨K, _, B, _, _, _, _, _, dim, _, _, _, _, _, _, _, _, _, _, _, _, q, lq,
    _, _, _, r, m, lr, hm, qr, rq⟩ := exists_numberField_halfIdeal_kernel P s
  obtain ⟨F, _, _, X, _, _, e, he⟩ := ModelDescent.exists_numberField_of_isogeny
    (RingOfIntegers.basis (P.E s)) B dim (P.cmVariety s) q r hm qr rq
  have h := ModelDescent.change_source_by_iso
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := X) (specMap F.val.toRingHom)) e
  have : IsSchemeTheoreticallyDominant (specMap F.val.toRingHom) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ F.val.injective
  exact ⟨F,inferInstance,X,inferInstance,inferInstance,_,h,
    ModelDescent.relativeDimension_of_complex_fibre X h.isPullback (P.smoothOfRelativeDimension_cmVariety s)⟩

/-- The same number-field fibre has an integral abelian scheme with full
order action over a nonempty principal open. All primes outside it form a
finite set. Both Cartesian comparisons are for the named stage. -/
theorem exists_cmVariety_integral_good_open (P : Parameters k) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (.of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ p ∧
      ∃ (r : 𝓞 K) (W : (Spec (.of (𝓞 K))).Opens) (_ : W = PrimeSpectrum.basicOpen r)
        (hW : (W : Set (Spec (.of (𝓞 K)))).Nonempty) (A : Over (W : Scheme.{0}))
        (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 (P.E s)) A)
        (u : (Over.map (genericInclOfNonempty (K := K) W hW)).obj X ⟶ A),
        IsGroupBaseChange (R := 𝓞 (P.E s)) _ u ∧ (W : Set (Spec (.of (𝓞 K))))ᶜ.Finite ∧
          ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (⟨v.asIdeal,v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∈ W →
            ModelDescent.HasCompleteGoodModelAt X v := by
  obtain ⟨K, _, X, _, _, p, hp, _⟩ := exists_cmVariety_numberField_fibre P s
  obtain ⟨r, W, eqn, ne, A, _, _, u, hu⟩ := ModelDescent.exists_good_principal_open X
  exact ⟨K,inferInstance,X,inferInstance,inferInstance,p,hp,r,W,eqn,ne,A,inferInstance,inferInstance,u,hu,
    (DedekindSpec.finite_compl_and_closed_of_isOpen_nonempty W ne).1,
    ModelDescent.hasCompleteGoodModelAt_of_mem_open X A hu⟩

end ERH.VacuumDescent.CubicalFibreModel
