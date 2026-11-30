import New.Derivatives.Vacuum.SpecialFibreThetaAction

/-! # Section content from nonzero geometric reduction -/

noncomputable section

namespace ERH.VacuumDescent.CubicalFibreModel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits New NumberField
open scoped Pointwise

/-- An integral section divisible by the extension of an ideal can have nonzero reduction
only if the ideal contains a coefficient that survives in the residue field. -/
private theorem exists_nonzero_coeff_of_reduction {A B k V W : Type*}
    [CommRing A] [CommRing B] [Field k] [AddCommGroup V] [Module B V]
    [AddCommGroup W] [Module k W] (φ : A →+* B) (ρ : B →+* k)
    (red : V →ₛₗ[ρ] W) (I : Ideal A) {v : V}
    (hv : v ∈ I.map φ • (⊤ : Submodule B V)) (hn : red v ≠ 0) :
    ∃ a ∈ I, ρ (φ a) ≠ 0 := by
  by_contra! h
  have sub : I.map φ ≤ RingHom.ker ρ := Ideal.map_le_iff_le_comap.mpr h
  apply hn
  exact Submodule.smul_induction_on hv
    (fun r hr w _ ↦ by rw [map_smulₛₗ, show ρ r = 0 from sub hr, zero_smul])
    (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero])

/-- Read a coefficient of the content ideal over the original field, even when the
cubical model and its section are defined over a larger field. -/
theorem exists_unit_content_coeff {K L : Type} [Field K] [NumberField K] [Field L]
    (e : K →+* ℂ) (σ : L →+* ℂ) (φ : 𝓞 K →+* 𝓞 L)
    (he : ∀ x, σ (φ x : L) = e (x : K))
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L))))
    (S : M.line.H0 (𝓞 L)) (I : Ideal (𝓞 K))
    (content : S ∈ I.map φ • (⊤ : Submodule (𝓞 L) (M.line.H0 (𝓞 L))))
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (nonzero : reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) S.prop.1 ≠ 0) :
    ∃ a ∈ I, ‖(ιₚ (e (a : K)) : ℂ_[p])‖ = 1 := by
  let R := embValRing (p := p)
  let η : 𝓞 L →+* R := (σ.comp (algebraMap (𝓞 L) L)).codRestrict R.toSubring
    (norm_ringOfIntegers_le (ιₚ.comp σ))
  let ρ := (IsLocalRing.residue R).comp η
  have eqbase : specMap ρ = residueBase σ p :=
    Spec.map_comp (CommRingCat.ofHom η) (CommRingCat.ofHom (IsLocalRing.residue R))
  let A := specialFibre σ M p
  let j : A.left ⟶ M.group.left := fibreMap σ M p
  have square : j ≫ M.group.hom = A.hom ≫ specMap ρ := by
    rw [eqbase]
    exact pullback.condition
  let red := Variety.pullSections (L := M.line) ρ square rfl
  have hn : red S ≠ 0 := by
    intro hz
    apply nonzero
    apply Subtype.ext
    funext i B x
    classical
    change (if LandsIn x ((fibrePower σ M p 1).opens i) then
      ∏ b : Fin 1, S.val (i b) B (x ≫ j) else 0) = 0
    split_ifs
    · rw [Fin.prod_univ_one]
      exact congrArg (fun v : (M.line.pull j).H0 (IsLocalRing.ResidueField R) ↦ v.val (i 0) B x) hz
    · rfl
  obtain ⟨a, ha, hn⟩ := exists_nonzero_coeff_of_reduction φ ρ red I content hn
  refine ⟨a, ha, ?_⟩
  have unit : IsUnit (η (φ a)) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    exact fun h ↦ hn ((IsLocalRing.residue_eq_zero_iff _).mpr h)
  let toCp : R →+* valRingCp p := (ιₚ.comp R.subtype).codRestrict _ fun r ↦ r.property
  have h := isUnit_integer_iff_norm_eq_one.mp (unit.map toCp)
  change ‖(ιₚ (σ (φ a : L)) : ℂ_[p])‖ = 1 at h
  rwa [he] at h

/-- An integral ideal of a number field is the unit ideal if it has a
unit coefficient in every finite reading of a fixed complex embedding. -/
theorem ideal_eq_top_of_unit_coeff {K : Type} [Field K] [NumberField K] (e : K →+* ℂ)
    (I : Ideal (𝓞 K))
    (h : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ a ∈ I, ‖(ιₚ (e (a : K)) : ℂ_[p])‖ = 1) :
    I = ⊤ := by
  by_contra hproper
  obtain ⟨v, him⟩ : ∃ v : FinPlace K, I ≤ v.asIdeal :=
    (IsDedekindDomain.HeightOneSpectrum.ideal_ne_top_iff_exists
      (RingOfIntegers.not_isField K) I).mp hproper
  obtain ⟨p, -, -, hp : (p : 𝓞 K) ∈ v.asIdeal, prime : p.Prime, -⟩ :=
    v.asIdeal.exists_prime_and_absNorm_eq_pow
  let : Fact p.Prime := ⟨prime⟩
  let liftΩ : K →ₐ[ℚ] New.Ω := IsAlgClosed.lift
  let : Algebra K New.Ω := liftΩ.toRingHom.toAlgebra
  obtain ⟨θ, hθ⟩ : ∃ θ : New.Ω →+* PadicAlgCl p, (intQpBar p).comap θ = placeOver v :=
    exists_comap_intQpBar_eq (v.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.mpr hp)
  let ψ := θ.comp (algebraMap K New.Ω)
  have place : placeOfEmb ψ = v :=
    (isPlaceOver_placeOfEmb θ).unique (by simpa [hθ] using v.isPlaceOver_placeOver)
  let : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.2 inferInstance
  obtain ⟨ι, hι⟩ : ∃ ι : ℂ ≃+* PadicAlgCl p, ∀ x : K, ι (e x) = ψ x :=
    exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl e ψ e.injective ψ.injective
  let : PadicPlace p := ⟨complexToCp (p := p) ι⟩
  obtain ⟨x, hx, hunit⟩ := h p
  have hxv : x ∈ (placeOfEmb ψ).asIdeal := place ▸ him hx
  have lt := (mem_placeOfEmb ψ x).mp hxv
  change ‖complexToCp ι (e (x : K))‖ = 1 at hunit
  rw [show ‖complexToCp ι (e (x : K))‖ = ‖ι (e (x : K))‖ from
    PadicComplex.norm_extends p (ι (e (x : K))), hι] at hunit
  exact lt.ne hunit

/-- The content over the field of definition, computed using integral divisibility
of the given section after base change. -/
def descendedSectionContent {K L : Type} [Field K] [Field L] (φ : 𝓞 K →+* 𝓞 L)
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))} (S : M.line.H0 (𝓞 L)) :
    Ideal (𝓞 K) :=
  sInf {I | S ∈ I.map φ • (⊤ : Submodule (𝓞 L) (M.line.H0 (𝓞 L)))}

/-- Every integral ideal dividing a section with nonzero degree-one reduction at
every reading is the unit ideal. In particular their infimum is the unit ideal. -/
theorem descendedSectionContent_eq_top {K L : Type} [Field K] [NumberField K] [Field L]
    (e : K →+* ℂ) (σ : L →+* ℂ) (φ : 𝓞 K →+* 𝓞 L)
    (he : ∀ x, σ (φ x : L) = e (x : K))
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))) (S : M.line.H0 (𝓞 L))
    (nonzero : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) S.prop.1 ≠ 0) :
    descendedSectionContent φ S = ⊤ := by
  apply top_unique
  apply le_sInf
  intro I hI
  exact (ideal_eq_top_of_unit_coeff e I fun p _ _ ↦
    exists_unit_content_coeff e σ φ he M S I hI p (nonzero p)).ge

end ERH.VacuumDescent.CubicalFibreModel
