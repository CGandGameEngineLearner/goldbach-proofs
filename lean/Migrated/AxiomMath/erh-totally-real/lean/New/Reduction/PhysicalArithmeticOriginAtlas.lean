import Lib.CM.Colmez.FaltingsHeightReindex
import New.Derivatives.Vacuum.StageMarkedTangentDescent
import New.Derivatives.Vacuum.ConjugateAssembly
import New.Derivatives.Vacuum.JointStageNormalization
import New.Derivatives.Divisibility.DivisibilityAssembly
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.QuasiAffine
import New.Derivatives.Vacuum.StageChartSeriesAtPlace
import New.Reduction.PhysicalPolynomialThetaStage

/-! # The arithmetic origin frame as a chart of the physical CM line -/

noncomputable section

open New NumberField MvPowerSeries ERH.PhysicalTransport ERH.IntrinsicWeil

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat New.Arakelov PointFn

/-- Formal étaleness tested on square-zero maps between affine test schemes. -/
private def uniqueAffineLifts {X S : Scheme.{0}} (f : X ⟶ S) : Prop :=
  ∀ ⦃C D : CommRingCat⦄ (ψ : C ⟶ D) [IsSqZeroExt ψ] (x : Spec D ⟶ X) (t : Spec C ⟶ S),
    x ≫ f = Spec.map ψ ≫ t → ∃! y : Spec C ⟶ X, Spec.map ψ ≫ y = x ∧ y ≫ f = t

private theorem uniqueAffineLifts_transport {X X' S S' : Scheme.{0}} (i : X ≅ X') (j : S ≅ S')
    {f : X ⟶ S} (h : uniqueAffineLifts f) : uniqueAffineLifts (i.inv ≫ f ≫ j.hom) := by
  intro C D ψ _ x t hx
  have square : (x ≫ i.inv) ≫ f = Spec.map ψ ≫ (t ≫ j.inv) := by
    apply (cancel_mono j.hom).mp
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using hx
  obtain ⟨y,⟨red,fac⟩,uniq⟩ := h ψ _ _ square
  refine ⟨y ≫ i.hom,⟨?_,?_⟩,?_⟩
  · rw [← Category.assoc,red,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  · simp only [Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc y,fac,Category.assoc,
      Iso.inv_hom_id,Category.comp_id]
  · intro z hz
    apply (cancel_mono i.inv).mp
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
    apply uniq
    refine ⟨by rw [← Category.assoc,hz.1],?_⟩
    apply (cancel_mono j.hom).mp
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using hz.2

private theorem uniqueAffineLifts_spec {A B : CommRingCat.{0}} (g : A ⟶ B) :
    uniqueAffineLifts (Spec.map g) ↔
      letI := g.hom.toAlgebra
      Algebra.FormallyEtale A B := by
  let := g.hom.toAlgebra
  constructor
  · intro lift
    apply Algebra.FormallyEtale.iff_comp_bijective.mpr
    intro C _ _ I hI
    rw [Function.bijective_iff_existsUnique]
    intro x
    let p := ofHom (Ideal.Quotient.mk I)
    have : IsSqZeroExt p := ⟨Ideal.Quotient.mk_surjective, fun {a b} ha hb ↦ by
      have aI : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ha
      have bI : b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hb
      exact (show a * b ∈ (⊥ : Ideal C) from hI ▸ (sq I).symm ▸ Ideal.mul_mem_mul aI bI)⟩
    let t := ofHom (algebraMap A C)
    let b := ofHom x.toRingHom
    have square : Spec.map b ≫ Spec.map g = Spec.map p ≫ Spec.map t := by
      rw [← Spec.map_comp,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext x.commutes))
    obtain ⟨y,⟨red,fac⟩,uniq⟩ := lift p _ _ square
    obtain ⟨v,rfl⟩ := Spec.map_surjective y
    have red' : v ≫ p = b := Spec.map_injective ((Spec.map_comp _ _).trans red)
    have fac' : g ≫ v = t := Spec.map_injective ((Spec.map_comp _ _).trans fac)
    let v' : B →ₐ[A] C := ⟨v.hom,ConcreteCategory.congr_hom fac'⟩
    refine ⟨v',AlgHom.ext (ConcreteCategory.congr_hom red'),?_⟩
    intro q hq
    apply AlgHom.ext
    have he := uniq (Spec.map (ofHom q.toRingHom)) ⟨?_,?_⟩
    · exact ConcreteCategory.congr_hom (Spec.map_injective he)
    · rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (AlgHom.congr_fun hq)))
    · rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext q.commutes))
  · intro hf C D ψ hp x t square
    obtain ⟨b,rfl⟩ := Spec.map_surjective x
    obtain ⟨a,rfl⟩ := Spec.map_surjective t
    have agree : g ≫ b = a ≫ ψ := Spec.map_injective (by simpa only [Spec.map_comp] using square)
    let := a.hom.toAlgebra
    let := (a ≫ ψ).hom.toAlgebra
    let u : B →ₐ[A] D := ⟨b.hom,ConcreteCategory.congr_hom agree⟩
    let p : C →ₐ[A] D := ⟨ψ.hom,fun _ ↦ rfl⟩
    let v := Algebra.FormallySmooth.liftOfSurjective u p hp.coe_surjective hp.isNilpotent_ker
    refine ⟨Spec.map (ofHom v.toRingHom),⟨?_,?_⟩,?_⟩
    · rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext
        (Algebra.FormallySmooth.liftOfSurjective_apply u p hp.coe_surjective hp.isNilpotent_ker)))
    · rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext v.commutes))
    · intro y hy
      obtain ⟨q,rfl⟩ := Spec.map_surjective y
      have fq : g ≫ q = a := Spec.map_injective ((Spec.map_comp _ _).trans hy.2)
      have red : q ≫ ψ = b := Spec.map_injective ((Spec.map_comp _ _).trans hy.1)
      let q' : B →ₐ[A] C := ⟨q.hom,ConcreteCategory.congr_hom fq⟩
      have eqn : q' = v := Algebra.FormallyUnramified.ext' ψ.hom hp.isNilpotent_ker _ _
        (fun c ↦ (ConcreteCategory.congr_hom red c).trans
          (Algebra.FormallySmooth.liftOfSurjective_apply u p hp.coe_surjective hp.isNilpotent_ker c).symm)
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (AlgHom.congr_fun eqn)))

open AffineSpace in
/-- Equality with a point of relative affine space reads the base and all the
chosen regular functions on the same ring-valued point. -/
private theorem coordinatePoint_iff {X S : Scheme.{0}} {I : Type} {B : CommRingCat}
    (f : X ⟶ S) (b : I → Γ(X, ⊤)) (x : Spec B ⟶ X) (t : Spec B ⟶ 𝔸(I; S)) :
    x ≫ homOfVector f b = t ↔
      x ≫ f = t ≫ 𝔸(I; S) ↘ S ∧
      ∀ i, ofSection (b i) B x = ofSection (coord S i) B t := by
  constructor
  · rintro rfl
    refine ⟨by rw [Category.assoc,homOfVector_over], fun i ↦ ?_⟩
    rw [← ofSection_appTop, homOfVector_appTop_coord]
  · rintro ⟨base,h⟩
    apply AffineSpace.hom_ext (by rwa [Category.assoc,homOfVector_over])
    intro i
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).1
    have e : ofSection (coord S i) B (x ≫ homOfVector f b) = ofSection (coord S i) B t := by
      rw [← ofSection_appTop, homOfVector_appTop_coord]
      exact h i
    have val (v : Spec B ⟶ 𝔸(I; S)) : evalSection v landsIn_top = v.appTop ≫ (Scheme.ΓSpecIso B).hom := by
      rw [evalSection,Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE]
      rfl
    simpa only [ofSection_eq landsIn_top,val,CommRingCat.comp_apply] using e

open AffineSpace in
/-- On any open, the chart lifting criterion for the restricted global
functions is precisely the lifting criterion for their map to affine space. -/
private theorem chart_iff_coordinateLifts {X S : Scheme.{0}} {I : Type}
    (f : X ⟶ S) (b : I → Γ(X, ⊤)) (W : X.Opens) :
    IsEtaleChart f W (fun i ↦ X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (b i)) ↔
      uniqueAffineLifts (W.ι ≫ homOfVector f b) := by
  let F := homOfVector f b
  let z := fun i ↦ X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (b i)
  have read {C : CommRingCat} (y : Spec C ⟶ X) (hy : LandsIn y W) (i : I) :
      ofSection (z i) _ y = ofSection (b i) _ y := ofSection_map _ _ hy
  have factor {C : CommRingCat} (y : Spec C ⟶ X) (hy : LandsIn y W) :
      ∃ v : Spec C ⟶ W, v ≫ W.ι = y := by
    refine ⟨IsOpenImmersion.lift W.ι y ?_,IsOpenImmersion.lift_fac ..⟩
    rw [W.range_ι]
    rintro _ ⟨v,rfl⟩
    exact hy (TopologicalSpace.Opens.mem_top v)
  have hit {C : CommRingCat} (y : Spec C ⟶ W) : LandsIn (y ≫ W.ι) W :=
    (show LandsIn W.ι W by simp [LandsIn]).comp _
  constructor
  · intro chart C D ψ hp x t square
    let d := 𝔸(I; S) ↘ S
    let a (i : I) := ofSection (coord S i) C t
    obtain ⟨base,vals⟩ := (coordinatePoint_iff f b (x ≫ W.ι) (Spec.map ψ ≫ t)).mp
      ((Category.assoc ..).trans square)
    have congruent : ψ ∘ a = (fun u ↦ ofSection u D (x ≫ W.ι)) ∘ z := by
      funext i
      exact ((isRegularOn_ofSection (coord S i) ψ t landsIn_top).symm.trans (vals i).symm).trans
        (read _ (hit x) i).symm
    obtain ⟨y,⟨red,v⟩,uniq⟩ := chart (t := t ≫ d) (x ≫ W.ι) a (hit x)
      (base.trans (Category.assoc ..)) congruent
    have hy : LandsIn y.left W := hp.landsIn_of_comp (red ▸ hit x)
    obtain ⟨u,hu⟩ := factor y.left hy
    have test {j : Spec C ⟶ W} (hj : j ≫ W.ι ≫ F = t) :
        (j ≫ W.ι) ≫ f = t ≫ d ∧ ∀ i, ofSection (b i) _ (j ≫ W.ι) = a i :=
      (coordinatePoint_iff f b _ _).mp ((Category.assoc ..).trans hj)
    refine ⟨u,⟨(cancel_mono W.ι).mp (by rw [Category.assoc,hu,red]),?_⟩,?_⟩
    · rw [← Category.assoc,hu]
      exact (coordinatePoint_iff f b _ _).mpr ⟨y.w,fun i ↦ (read _ hy i).symm.trans (congrFun v i)⟩
    · intro j hj
      obtain ⟨hf,hv⟩ := test hj.2
      let y' : Over.mk (t ≫ d) ⟶ Over.mk f := Over.homMk (j ≫ W.ι) hf
      have eqn := uniq y' ⟨(Category.assoc ..).symm.trans (congrArg (· ≫ W.ι) hj.1),
        funext fun i ↦ (read _ (hit j) i).trans (hv i)⟩
      apply (cancel_mono W.ι).mp
      exact (congrArg Over.Hom.left eqn).trans hu.symm
  · intro lifts C D ψ hp t x l hx base vals
    let t' := homOfVector t (fun i ↦ (Scheme.ΓSpecIso C).inv (l i))
    have atT (i : I) : ofSection (coord S i) _ t' = l i := by
      change ofSection (coord S i) _ (𝟙 _ ≫ t') = _
      rw [← ofSection_appTop,homOfVector_appTop_coord]
      simpa only [Spec.map_id,CommRingCat.id_apply] using ofSection_ΓSpecIso_inv (𝟙 C) (l i)
    obtain ⟨u,hu⟩ := factor x hx
    have square : u ≫ W.ι ≫ F = Spec.map ψ ≫ t' := by
      rw [← Category.assoc,hu]
      apply (coordinatePoint_iff f b _ _).mpr
      refine ⟨by rwa [Category.assoc,homOfVector_over], fun i ↦ ?_⟩
      rw [isRegularOn_ofSection (coord S i) ψ t' landsIn_top,atT]
      exact (read _ hx i).symm.trans (congrFun vals i).symm
    obtain ⟨v,⟨red,vf⟩,uniq⟩ := lifts ψ u t' square
    have vtest := (coordinatePoint_iff f b (v ≫ W.ι) t').mp ((Category.assoc ..).trans vf)
    let y : Over.mk t ⟶ Over.mk f := Over.homMk (v ≫ W.ι)
      (vtest.1.trans (homOfVector_over ..))
    refine ⟨y,⟨(Category.assoc ..).symm.trans ((congrArg (· ≫ W.ι) red).trans hu),
      funext fun i ↦ (read _ (hit v) i).trans ((vtest.2 i).trans (atT i))⟩,?_⟩
    intro y' hy'
    have hy : LandsIn y'.left W := hp.landsIn_of_comp (hy'.1 ▸ hx)
    obtain ⟨v',h'⟩ := factor y'.left hy
    have eqn := uniq v' ⟨(cancel_mono W.ι).mp (by rw [Category.assoc,h',hy'.1,hu]),?_⟩
    · exact Over.OverMorphism.ext (h'.symm.trans (congrArg (· ≫ W.ι) eqn))
    · rw [← Category.assoc,h']
      apply (coordinatePoint_iff f b _ _).mpr
      exact ⟨y'.w.trans (homOfVector_over ..).symm,fun i ↦
        (read _ hy i).symm.trans ((congrFun hy'.2 i).trans (atT i).symm)⟩

/-- For a finitely presented morphism between affine schemes, unique affine
square-zero lifts characterize ordinary scheme-theoretic étaleness. -/
private theorem etale_iff_affineLifts {X S : Scheme.{0}} [IsAffine X] [IsAffine S]
    (f : X ⟶ S) [LocallyOfFinitePresentation f] : Etale f ↔ uniqueAffineLifts f := by
  let g := f.appTop
  let := g.hom.toAlgebra
  have forward : X.isoSpec.inv ≫ f ≫ S.isoSpec.hom = Spec.map g := by
    apply (cancel_epi X.isoSpec.hom).mp
    simp only [Iso.hom_inv_id_assoc]
    exact Scheme.toSpecΓ_naturality f
  have back : X.isoSpec.hom ≫ Spec.map g ≫ S.isoSpec.inv = f := by
    rw [← forward]
    simp only [Iso.hom_inv_id_assoc, Category.assoc,Iso.hom_inv_id,Category.comp_id]
  constructor
  · intro hf
    have he : Etale (Spec.map g) := forward ▸ inferInstanceAs (Etale (X.isoSpec.inv ≫ f ≫ S.isoSpec.hom))
    have ring : g.hom.Etale := HasRingHomProperty.Spec_iff.mp he
    have lift := (uniqueAffineLifts_spec g).mpr ring.toAlgebra.formallyEtale
    exact back ▸ uniqueAffineLifts_transport X.isoSpec.symm S.isoSpec.symm lift
  · intro lift
    have specLift : uniqueAffineLifts (Spec.map g) := forward ▸ uniqueAffineLifts_transport X.isoSpec S.isoSpec lift
    have ring : g.hom.Etale := ⟨(uniqueAffineLifts_spec g).mp specLift, f.finitePresentation_appTop⟩
    have : Etale (Spec.map g) := HasRingHomProperty.Spec_iff.mpr ring
    exact back ▸ inferInstanceAs (Etale (X.isoSpec.hom ≫ Spec.map g ≫ S.isoSpec.inv))

open AffineSpace in
/-- If a fixed tuple is étale locally at every point of an affine open,
then it is an étale chart on that open. -/
private theorem chart_on_affine_of_local {S X : Scheme.{0}} [IsAffine S] [IsLocallyNoetherian S]
    (f : X ⟶ S) [LocallyOfFiniteType f] {I : Type} [Finite I]
    (b : I → Γ(X,⊤)) (V : X.Opens) (hV : IsAffineOpen V)
    (near : ∀ x ∈ V, ∃ W : X.Opens, x ∈ W ∧
      IsEtaleChart f W (fun i ↦ X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (b i))) :
    IsEtaleChart f V (fun i ↦ X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (b i)) := by
  let F := homOfVector f b
  let d := 𝔸(I; S) ↘ S
  have : IsLocallyNoetherian 𝔸(I; S) := LocallyOfFiniteType.isLocallyNoetherian d
  have : LocallyOfFiniteType (F ≫ d) := (homOfVector_over f b).symm ▸ inferInstanceAs (LocallyOfFiniteType f)
  have : LocallyOfFiniteType F := locallyOfFiniteType_of_comp F d
  have : IsAffine (V : Scheme) := hV
  apply (chart_iff_coordinateLifts f b V).mpr
  apply (etale_iff_affineLifts (V.ι ≫ F)).mp
  have loc (x : V) : ∃ A : X.Opens, (x : X) ∈ A ∧ Etale (A.ι ≫ F) := by
    obtain ⟨W,hx,et⟩ := near x x.property
    obtain ⟨A,hA,xA,leW⟩ := exists_isAffineOpen_mem_and_subset hx
    have : IsAffine (A : Scheme) := hA
    have incl : A ≤ W := leW
    have small := IsEtaleChart.mono incl et
    have eqn (i : I) : X.presheaf.map (homOfLE incl).op
        (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (b i)) =
        X.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op (b i) := by
      exact ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE (le_top : W ≤ ⊤)).op
        (homOfLE incl).op).symm (b i)
    simp only [eqn] at small
    exact ⟨A,xA,(etale_iff_affineLifts _).mpr ((chart_iff_coordinateLifts f b A).mp small)⟩
  choose A hx hA using loc
  have : IsZariskiLocalAtSource @Etale.{0} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Etale.{0}) (f := V.ι ≫ F) (fun x : V ↦ V.ι ⁻¹ᵁ A x)
  · exact top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hx x⟩
  · intro x
    have he := IsZariskiLocalAtSource.comp (P := @Etale.{0}) (hA x) (V.ι ∣_ A x)
    rwa [← Category.assoc,morphismRestrict_ι,Category.assoc] at he

/-- The valuation rings used to read the physical model cover the entire
spectrum of the coefficient integers, including the generic point. -/
private theorem exists_integralBase_preimage (F : IntermediateField ℚ ℂ) [NumberField F]
    (x : PrimeSpectrum (𝓞 F)) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : PadicPlace p), x ∈ Set.range (integralBase F.val.toRingHom p) := by
  by_cases hx : x.asIdeal = ⊥
  · let h : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
    obtain ⟨ι, _⟩ := exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
      (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2))
      (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl 2)).injective
    let pl : PadicPlace 2 := ⟨complexToCp ι⟩
    refine ⟨2, h, pl, ⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    rw [hx]
    ext a
    change ((⟨((a : F) : ℂ), _⟩ : embValRing (p := 2)) = 0) ↔ a = 0
    constructor
    · intro z
      exact Subtype.ext (Subtype.ext (congrArg (fun v : embValRing (p := 2) ↦ (v : ℂ)) z))
    · rintro rfl
      rfl
  · let hm : x.asIdeal.IsMaximal := x.isPrime.isMaximal hx
    obtain ⟨p, hp, atp⟩ := ERH.MarkedCotangent.exists_prime_natCast_mem x.isPrime
      (Ideal.absNorm x.asIdeal) (mt Ideal.absNorm_eq_zero_iff.1 hx) (Ideal.absNorm_mem x.asIdeal)
    let hp' : Fact p.Prime := ⟨hp⟩
    obtain ⟨pl, centre⟩ := IntegralCMStage.exists_padicPlace_of_prime p x.asIdeal atp
    let : PadicPlace p := pl
    let := geometricChartAlgebra p
    let R := embValRing (p := p)
    let f : R →+* IsLocalRing.ResidueField (valRingCp p) :=
      (IsLocalRing.residue (valRingCp p)).comp (algebraMap R (valRingCp p))
    let g : 𝓞 F →+* R := (F.val.toRingHom.comp (algebraMap (𝓞 F) F)).codRestrict
      R.toSubring (norm_ringOfIntegers_le (ιₚ.comp F.val.toRingHom))
    refine ⟨p, hp', pl, ⟨RingHom.ker f, RingHom.ker_isPrime f⟩, PrimeSpectrum.ext ?_⟩
    ext a
    change f (g a) = 0 ↔ a ∈ x.asIdeal
    rw [centre a]
    change IsLocalRing.residue (valRingCp p) (algebraMap R (valRingCp p) (g a)) = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      New.isUnit_integer_iff_norm_eq_one]
    have hle := (algebraMap R (valRingCp p) (g a)).2
    change ¬ ‖pl.ιₚ ((a : F) : ℂ)‖ = 1 ↔ ‖pl.ιₚ ((a : F) : ℂ)‖ < 1
    exact ⟨lt_of_le_of_ne hle, fun h ↦ h.ne⟩

/-- The coordinate ring of a physical valuation model is flat over the
coefficient integers, including at ramified coefficient primes. -/
private theorem flat_integralBaseRing (F : IntermediateField ℚ ℂ) [NumberField F]
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ((F.val.toRingHom.comp (algebraMap (𝓞 F) F)).codRestrict (embValRing (p := p)).toSubring
      (norm_ringOfIntegers_le (ιₚ.comp F.val.toRingHom))).Flat := by
  let V := embValRing (p := p)
  let g : 𝓞 F →+* V := (F.val.toRingHom.comp (algebraMap (𝓞 F) F)).codRestrict V.toSubring
    (norm_ringOfIntegers_le (ιₚ.comp F.val.toRingHom))
  let := g.toAlgebra
  have inj : Function.Injective g := fun x y h ↦ Subtype.ext
    (F.val.toRingHom.injective (congrArg (fun t : V ↦ (t : ℂ)) h))
  let : Module.IsTorsionFree (𝓞 F) V := Module.IsTorsionFree.of_smul_eq_zero fun a v h ↦ by
    change g a * v = 0 at h
    exact (mul_eq_zero.mp h).imp_left fun h ↦ inj (h.trans (map_zero g).symm)
  exact inferInstanceAs (Module.Flat (𝓞 F) V)

open New.Variety New.WeakNeron.TorsionPolarization in
/-- If a geometric projective coordinate is a unit at a point of a flat
base change, some global coefficient section is a unit at its image.
The same assertion holds for the reduced or generic point of every fibre. -/
private theorem exists_section_unit_above {R S I J : Type} [CommRing R] [CommRing S]
    (g : R →+* S) (flat : g.Flat) (X : Over (Spec (.of R))) (Y : Over (Spec (.of S)))
    [CompactSpace X.left] [QuasiSeparatedSpace X.left] (π : Y.left ⟶ X.left)
    (cart : IsPullback π Y.hom X.hom (specMap g)) (L : LineBundle X.left I)
    (H : LineBundle Y.left J) (linear : H.IsLinearSystem) (cls : (L.pull π).picClass = H.picClass)
    (z : Y.left) : ∃ (u : L.H0 R) (U : X.left.Opens), π z ∈ U ∧ NonvanishingOn L u.val U := by
  let y := Y.left.fromSpecResidueField z
  obtain ⟨i,hi⟩ := (L.pull π).exists_landsIn y
  obtain ⟨j,hj⟩ := H.exists_landsIn y
  obtain ⟨φ,frame,unit,ev⟩ := exists_isSectionLift (X := Y) (L := H) (N := L.pull π) (𝟙 Y)
    (by simpa using cls)
  let t := φ (coordSection linear j)
  have hj' : LandsIn (y ≫ Over.Hom.left (𝟙 Y)) (H.opens j) := by simpa using hj
  have nonzero : t.val i _ y ≠ 0 := by
    have val := ev (coordSection linear j) i j _ y hi hj'
    simp only [Over.id_left,Category.comp_id,coordSection_val,H.transition_self j _ _ hj,mul_one] at val
    exact val ▸ (unit.2 (i,j) _ y (landsIn_inf.mpr ⟨hi,landsIn_preimage.mpr hj'⟩)).ne_zero
  obtain ⟨n,c,u,reads⟩ := CubePerf.DedekindUniq.exists_sum_sections_of_flat g flat X Y π cart L t
  obtain ⟨a,ha⟩ : ∃ a, (u a).val i _ (y ≫ π) ≠ 0 := by
    by_contra! hz
    exact nonzero ((reads i _ y hi).trans (Finset.sum_eq_zero fun a _ ↦ by rw [hz a,mul_zero]))
  obtain ⟨U,_,cut⟩ := sectionUnitLocus L (u a).prop.1
  have contains : LandsIn (y ≫ π) U := (cut i _ _ (landsIn_preimage.mp hi)).mpr ha.isUnit
  refine ⟨u a,U,?_,cut⟩
  exact (congrArg (fun z' : Y.left ↦ π z' ∈ U)
    (Y.left.fromSpecResidueField_apply z (IsLocalRing.closedPoint (Y.left.residueField z)))).mp
    (landsIn_iff_mem.mp contains)

open New.Variety New.WeakNeron.TorsionPolarization in
/-- A finite family of actual sections over the coefficient integers generates
every power of degree at least two of the physical signed line. -/
theorem physicalIntegralModel_finiteSectionCover_of_two_le (P : Parameters k) (s d : ℕ) (hd : 2 ≤ d) :
    let M := physicalIntegralModel P s
    let A := M.stage.principal.group
    let L := M.stage.principal.line
    ∃ (J : Type) (_ : Finite J) (u : J → (L.pow d).H0 (𝓞 M.F))
      (U : J → A.left.Opens), TopologicalSpace.IsOpenCover U ∧ ∀ j, NonvanishingOn (L.pow d) (u j).val (U j) := by
  classical
  intro M A L
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : QuasiSeparatedSpace A.left := (quasiSeparated_iff_quasiSeparatedSpace A.hom).mp inferInstance
  have point (x : A.left) : ∃ (u : (L.pow d).H0 (𝓞 M.F)) (U : A.left.Opens),
      x ∈ U ∧ NonvanishingOn (L.pow d) u.val U := by
    obtain ⟨p,hp,pl,q,hq⟩ := exists_integralBase_preimage M.F (A.hom x)
    let G := canonicalCMStage P s
    obtain ⟨⟨_,V₂,c₂,h₂⟩,⟨_,V₃,c₃,h₃⟩⟩ := GeometricSuppliers.exists_linearSystem_two_and_three_of_principal
      G.principal (canonicalCMStage_cube_fib P s) G.parallelogram p
    obtain ⟨_,H,cls,linear⟩ := GeometricSuppliers.exists_linearSystem_of_two_three c₂ h₂ c₃ h₃ hd
    let f := integralBase M.F.val.toRingHom p
    let Y := (Over.pullback f).obj A
    let π := pullback.fst A.hom f
    obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := A.hom) (g := f) x q hq.symm
    have same : ((L.pow d).pull π).picClass = H.picClass := by
      rw [cls]
      change ((L.pow d).pull π).picClass = d • ((L.pow 1).pull π).picClass
      simp only [← Pic.pull_picClass, LineBundle.picClass_pow, one_smul, map_nsmul]
    obtain ⟨u,U,hit,cut⟩ := exists_section_unit_above _ (flat_integralBaseRing M.F p) A Y π
      (.of_hasPullback ..) (L.pow d) H linear same z
    exact ⟨u,U,hz ▸ hit,cut⟩
  choose u U hit cut using point
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover (fun x : A.left ↦ (U x : Set A.left))
    (fun x ↦ (U x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x,hit x⟩)
  refine ⟨T,inferInstance,fun j ↦ u j,fun j ↦ U j,?_,fun j ↦ cut j⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y,hy⟩,hxy⟩

open New.Variety New.WeakNeron.TorsionPolarization in
/-- The global square already supplies a finite generating cover of a positive power. -/
theorem physicalIntegralModel_finiteSectionCover (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let A := M.stage.principal.group
    let L := M.stage.principal.line
    ∃ (d : ℕ) (_ : 0 < d) (J : Type) (_ : Finite J) (u : J → (L.pow d).H0 (𝓞 M.F))
      (U : J → A.left.Opens), TopologicalSpace.IsOpenCover U ∧ ∀ j, NonvanishingOn (L.pow d) (u j).val (U j) :=
  ⟨2, by decide, physicalIntegralModel_finiteSectionCover_of_two_le P s 2 le_rfl⟩

/-- Any physical framed open is quasi-affine. Global regular functions
separate points over every valuation-ring reading. Lifting a pair with
common affinization to one residue field tests both points in the same reading. -/
theorem physicalIntegralModel_quasiAffine_framedPower (P : Parameters k) (s : ℕ)
    {I : Type} (N : LineBundle (physicalIntegralModel P s).stage.principal.group.left I)
    {d : ℕ} (hd : 0 < d) (cls : N.picClass = d • (physicalIntegralModel P s).stage.principal.line.picClass)
    (U : (physicalIntegralModel P s).stage.principal.group.left.Opens)
    {w : I → PointFn U} (hw : (N.pull U.ι).IsFrame w) :
    Scheme.IsQuasiAffine (U : Scheme) := by
  let M := physicalIntegralModel P s
  let X : Scheme := U
  let D := M.stage.principal
  let f : X ⟶ Spec (of (𝓞 M.F)) := U.ι ≫ D.group.hom
  let a := X.toSpecΓ
  let g := Spec.map f.appTop ≫ (Spec (of (𝓞 M.F))).isoSpec.inv
  have fac : a ≫ g = f := by
    dsimp only [a,g]
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc, Scheme.toSpecΓ_isoSpec_inv,
      Category.comp_id]
  have : LocallyOfFiniteType (a ≫ g) := fac ▸ inferInstanceAs (LocallyOfFiniteType (U.ι ≫ D.group.hom))
  have : LocallyOfFiniteType a := locallyOfFiniteType_of_comp a g
  have : IsSeparated (a ≫ g) := fac ▸ inferInstanceAs (IsSeparated (U.ι ≫ D.group.hom))
  have : IsSeparated a := IsSeparated.of_comp a g
  have : IsLocallyNoetherian D.group.left := LocallyOfFiniteType.isLocallyNoetherian D.group.hom
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian U.ι
  have : CompactSpace D.group.left := QuasiCompact.compactSpace_of_compactSpace D.group.hom
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace U.ι
  have inj : Function.Injective a := by
    intro x y eqn
    obtain ⟨v, vx, vy⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := a) x y eqn
    let l := pullback.fst a a
    let r := pullback.snd a a
    have side : l ≫ f = r ≫ f := by rw [← fac, ← Category.assoc, pullback.condition, Category.assoc]
    obtain ⟨p,hp,pl,q,hq⟩ := exists_integralBase_preimage M.F ((l ≫ f) v)
    let b := integralBase M.F.val.toRingHom p
    obtain ⟨t,tv,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := l ≫ f) (g := b) v q hq.symm
    let Z := pullback (l ≫ f) b
    let e := Z.fromSpecResidueField t
    let u := e ≫ pullback.fst (l ≫ f) b
    let c := e ≫ pullback.snd (l ≫ f) b
    have leftOver : (u ≫ l) ≫ f = c ≫ b := by
      simp only [u,c,Category.assoc,pullback.condition]
    have rightOver : (u ≫ r) ≫ f = c ≫ b := by
      rw [Category.assoc, ← side, ← Category.assoc]
      exact leftOver
    obtain ⟨_,_,fs,sep⟩ := physicalIntegralModel_separatingFunctions_of_framedPower P s N hd cls U w hw M.F.val.toRingHom p
    have equal : (u ≫ l) ≫ a = (u ≫ r) ≫ a := by simp only [Category.assoc,l,r,pullback.condition]
    have top : (u ≫ l).appTop = (u ≫ r).appTop := by
      apply Spec.map_injective
      apply (cancel_epi (Spec _).toSpecΓ).mp
      simpa only [← Scheme.toSpecΓ_naturality] using equal
    have same := sep _ c (u ≫ l) (u ≫ r) (by simpa only [Category.assoc] using leftOver) (by simpa only [Category.assoc] using rightOver) (fun i ↦ by
      rw [ofSection_eq landsIn_top, ofSection_eq landsIn_top]
      change ((u ≫ l).appTop ≫ _) _ = ((u ≫ r).appTop ≫ _) _
      rw [top])
    let q₀ : Spec (Z.residueField t) := IsLocalRing.closedPoint _
    have hv : u q₀ = v := (congrArg (fun q : Z ↦ pullback.fst (l ≫ f) b q)
      (Z.fromSpecResidueField_apply t q₀)).trans tv
    have coord := congrArg (fun m : Spec (Z.residueField t) ⟶ X ↦ m q₀) same
    exact vx.symm.trans ((congrArg l hv.symm).trans (coord.trans ((congrArg r hv).trans vy)))
  have : LocallyQuasiFinite a := LocallyQuasiFinite.of_injective inj
  have : IsAffine a.normalization := isAffine_of_isAffineHom a.fromNormalization
  exact Scheme.IsQuasiAffine.of_isImmersion a.toNormalization

/-- Any physical framed open is quasi-affine. Global regular functions
separate points over every valuation-ring reading. Lifting a pair with
common affinization to one residue field tests both points in the same reading. -/
theorem physicalIntegralModel_quasiAffine_frame (P : Parameters k) (s : ℕ)
    (U : (physicalIntegralModel P s).stage.principal.group.left.Opens)
    {w : (physicalIntegralModel P s).stage.principal.chart → PointFn U}
    (hw : ((physicalIntegralModel P s).stage.principal.line.pull U.ι).IsFrame w) :
    Scheme.IsQuasiAffine (U : Scheme) :=
  physicalIntegralModel_quasiAffine_framedPower P s _ Nat.one_pos (one_smul _ _).symm U hw

/-- A quasi-affine scheme proper over an affine scheme is affine. -/
private theorem affine_of_proper_quasiAffine {X Y : Scheme.{0}} [Scheme.IsQuasiAffine X]
    [IsAffine Y] (f : X ⟶ Y) [IsProper f] : IsAffine X := by
  let g := Spec.map f.appTop ≫ Y.isoSpec.inv
  have fac : X.toSpecΓ ≫ g = f := by
    dsimp only [g]
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
  have : IsProper (X.toSpecΓ ≫ g) := fac ▸ inferInstanceAs (IsProper f)
  have : IsProper X.toSpecΓ := IsProper.of_comp X.toSpecΓ g
  have : IsClosedImmersion X.toSpecΓ := IsClosedImmersion.of_isPreimmersion _ X.toSpecΓ.isClosedMap.isClosed_range
  exact isAffine_of_isAffineHom X.toSpecΓ

open New.Variety New.WeakNeron.TorsionPolarization in
/-- Every prescribed power of degree at least two has global projective coordinates
whose standard opens on the physical integral model are affine. -/
theorem physicalIntegralModel_affineLinearSystem (P : Parameters k) (s d : ℕ) (hd : 2 ≤ d) :
    let M := physicalIntegralModel P s
    let A := M.stage.principal.group
    let L := M.stage.principal.line
    ∃ (J : Type) (_ : Finite J) (H : LineBundle A.left J), H.picClass = d • L.picClass ∧
      H.IsLinearSystem ∧ ∀ j, IsAffineOpen (H.opens j) := by
  classical
  intro M A L
  obtain ⟨J,_,u,U,cover,cut⟩ := physicalIntegralModel_finiteSectionCover_of_two_le P s d hd
  have pos : 0 < d := by omega
  let N := L.pow d
  obtain ⟨g,cls,hg⟩ := N.exists_picClass_eq_pull_hyperplane (𝟙 A.left)
    (s := fun i ↦ (u i).val) (fun i ↦ (u i).prop.1) (by
      intro i K _ y hy
      obtain ⟨t, ht⟩ := exists_landsIn_of_isOpenCover cover y
      simpa using ⟨t, ((cut t i _ y (by simpa using hy)).mp ht).ne_zero⟩)
  let H := (ProjSpace.hyperplaneBundle J).pull g
  let f := Limits.prod.lift g A.hom
  let D := (ProjSpace.hyperplaneBundle J).pull (Limits.prod.fst : ProjSpace J ⨯ Spec (.of (𝓞 M.F)) ⟶ ProjSpace J)
  have same (i : J) : H.opens i = U i := by
    ext x
    let y := A.left.fromSpecStalk x
    obtain ⟨j,hj⟩ := N.exists_landsIn y
    have h : LandsIn y (H.opens i) ↔ LandsIn y (U i) :=
      ((hg j _ y hj).landsIn_iff_isUnit i).trans (cut i j _ y hj).symm
    simpa [y,landsIn_iff_mem] using h
  have fstAff : IsAffineHom (Limits.prod.fst : ProjSpace J ⨯ Spec (.of (𝓞 M.F)) ⟶ ProjSpace J) :=
    MorphismProperty.of_isPullback (.flip (.of_hasBinaryProduct' (ProjSpace J) (Spec (.of (𝓞 M.F))))) inferInstance
  have sndProper : IsProper (Limits.prod.snd : ProjSpace J ⨯ Spec (.of (𝓞 M.F)) ⟶ _) := isProjEmbedding_projSpace.isProper
  have comp : IsProper (f ≫ Limits.prod.snd) := by simpa [f] using (inferInstance : IsProper A.hom)
  have : IsProper f := IsProper.of_comp f Limits.prod.snd
  have aff (i : J) : IsAffineOpen (H.opens i) := by
    have frame : (N.pull (U i).ι).IsFrame (fun j ↦ ((u i).val j).pull (U i).ι) := by
      refine ⟨(u i).prop.1.pull _, fun j B y h ↦ (cut i j _ _ (landsIn_preimage.mp h)).mp ?_⟩
      exact fun x _ ↦ (y x).property
    have powerClass : N.picClass = d • L.picClass := LineBundle.picClass_pow (L := L) d
    have quasi := physicalIntegralModel_quasiAffine_framedPower P s N pos powerClass (U i) frame
    have pre : f ⁻¹ᵁ (D.opens i) = H.opens i := by
      simp only [D,H,LineBundle.pull_opens,← Scheme.Hom.comp_preimage,f,Limits.prod.lift_fst]
    have : Scheme.IsQuasiAffine ((f ⁻¹ᵁ D.opens i) : Scheme) := (pre.trans (same i)).symm ▸ quasi
    have : IsAffine (D.opens i : Scheme) := (ProjSpace.isAffineOpen_chart i).preimage _
    rw [← pre]
    exact affine_of_proper_quasiAffine (f ∣_ D.opens i)
  exact ⟨J,inferInstance,H,cls.symm.trans (LineBundle.picClass_pow d),
    ProjSpace.isLinearSystem_hyperplaneBundle.pull g,aff⟩

open New.Variety New.WeakNeron.TorsionPolarization in
/-- All sufficiently large powers embed over the coefficient integers, including
consecutive exponents. The threshold is fixed before the exponent is chosen. -/
theorem physicalIntegralModel_eventualProjectivePowers (P : Parameters k) (s : ℕ) :
    let G := (physicalIntegralModel P s).stage
    ∃ n : ℕ, ∀ d ≥ n, ∃ (J : Type) (_ : Finite J) (H : LineBundle G.principal.group.left J),
      H.IsProjEmbedding G.principal.group.hom ∧ H.picClass = d • G.principal.line.picClass := by
  intro G
  let A := G.principal.group
  obtain ⟨_,_,S₂,c₂,lin₂,aff₂⟩ := physicalIntegralModel_affineLinearSystem P s 2 le_rfl
  obtain ⟨_,_,S₃,c₃,lin₃,_⟩ := physicalIntegralModel_affineLinearSystem P s 3 (by decide)
  let := isIntegral_left_of_isAbelianScheme A
  obtain ⟨b,hb⟩ := exists_projective_powers_of_affine_system A S₂ lin₂ aff₂
  obtain ⟨_,_,H,cls,emb⟩ := hb b le_rfl
  have c : H.picClass = (b * 2) • G.principal.line.picClass := by rw [cls,c₂,smul_smul]
  exact ⟨b * 2 + 2, fun _ hd ↦ PrincipalThetaModel.exists_projectiveSystem_of_two_three
    emb c lin₂ c₂ lin₃ c₃ hd⟩

open New.Variety in
/-- Over the coefficient integers themselves, a positive multiple of the
chosen signed polarization has a finite projective embedding. -/
theorem physicalIntegralModel_globalProjectivePower (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let A := M.stage.principal.group
    let L := M.stage.principal.line
    ∃ (J : Type) (_ : Finite J) (e : ℕ) (_ : 0 < e) (B : LineBundle A.left J),
      B.IsProjEmbedding A.hom ∧ B.picClass = e • L.picClass := by
  intro M A L
  obtain ⟨n,h⟩ := physicalIntegralModel_eventualProjectivePowers P s
  obtain ⟨J,fin,B,emb,cls⟩ := h (n+1) (Nat.le_succ n)
  exact ⟨J,fin,n+1,Nat.succ_pos n,B,emb,cls⟩

open New.Variety in
/-- One positive power of the physical line has a projective presentation over
each member of a valuation cover of its integral base. The exponent is fixed
before the point of the coefficient spectrum is chosen. -/
theorem physicalIntegralModel_uniformProjectivePower (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    ∃ d : ℕ, 0 < d ∧ ∀ x : PrimeSpectrum (𝓞 M.F),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : PadicPlace p),
        let f := integralBase M.F.val.toRingHom p
        let A := (Over.pullback f).obj G.principal.group
        x ∈ Set.range f ∧ ∃ (I : Type) (_ : Finite I) (H : LineBundle A.left I),
          H.IsProjEmbedding A.hom ∧ H.picClass = d • Pic.pull (pullback.fst G.principal.group.hom f)
            G.principal.line.picClass := by
  intro M G
  obtain ⟨J,fin,d,pos,B,emb,cls⟩ := physicalIntegralModel_globalProjectivePower P s
  refine ⟨d,pos,fun x ↦ ?_⟩
  obtain ⟨p,hp,pl,hit⟩ := exists_integralBase_preimage M.F x
  let f := integralBase M.F.val.toRingHom p
  let π := pullback.fst G.principal.group.hom f
  exact ⟨p,hp,pl,hit,J,fin,B.pull π,emb.of_isPullback (.of_hasPullback ..),
    (congrArg (Pic.pull π) cls).trans (map_nsmul _ _ _)⟩

/-- One threshold works for every exponent and every finite canonical overfield. -/
theorem _root_.ERH.canonicalCMStageOver_eventualProjectivePowers (P : Parameters k) (s : ℕ) :
    ∃ n : ℕ, ∀ d ≥ n, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (j : canonicalCMStageField P s ≤ K),
      let G := canonicalCMStageOver P s K j
      ∃ (J : Type) (_ : Finite J) (B : LineBundle G.principal.group.left J),
        B.IsProjEmbedding G.principal.group.hom ∧ B.picClass = d • G.principal.line.picClass := by
  obtain ⟨n,h⟩ := physicalIntegralModel_eventualProjectivePowers P s
  refine ⟨n,?_⟩
  intro d hd K _ j G
  obtain ⟨J,fin,B,emb,cls⟩ := h d hd
  let G₀ := (canonicalCMStage P s).toIntegralCMStage P s
  let G₁ := G.toIntegralCMStage P s
  let := G₀.action
  let := G₁.action
  obtain ⟨π,cart,line,_⟩ := (show G₀.IsSignedPullback j G₁ from canonicalCMStageOver_signedPullback P s K j)
  let B₀ : LineBundle G₀.principal.group.left J := B
  have cls₀ : B₀.picClass = d • G₀.principal.line.picClass := cls
  refine ⟨J,fin,B₀.pull π.left,emb.of_isPullback cart.1,?_⟩
  exact (congrArg (Pic.pull π.left) cls₀).trans
    ((map_nsmul (Pic.pull π.left) d G₀.principal.line.picClass).trans (congrArg (d • ·) line.symm))

/-- The same exponent embeds the marked line on every canonical overfield
stage, including the compositum used by the joint theta model. -/
theorem _root_.ERH.canonicalCMStageOver_globalProjectivePower (P : Parameters k) (s : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (j : canonicalCMStageField P s ≤ K),
      let G := canonicalCMStageOver P s K j
      ∃ (J : Type) (_ : Finite J) (B : LineBundle G.principal.group.left J),
        B.IsProjEmbedding G.principal.group.hom ∧ B.picClass = d • G.principal.line.picClass := by
  obtain ⟨n,h⟩ := canonicalCMStageOver_eventualProjectivePowers P s
  exact ⟨n+1,Nat.succ_pos n,h _ (Nat.le_succ n)⟩

/-- A closed subset of an affine scheme has a single principal neighborhood
inside any specified open containing it. -/
private theorem exists_basicOpen_closed {R : CommRingCat} (C : Set (PrimeSpectrum R))
    (hc : IsClosed C) (W : TopologicalSpace.Opens (PrimeSpectrum R)) (hW : C ⊆ W.1) :
    ∃ j : R, C ⊆ PrimeSpectrum.basicOpen j ∧ PrimeSpectrum.basicOpen j ≤ W := by
  classical
  let J := PrimeSpectrum.vanishingIdeal W.1ᶜ
  let I := PrimeSpectrum.vanishingIdeal C
  have closed : IsClosed W.1ᶜ := W.isOpen.isClosed_compl
  have h : I ⊔ J = ⊤ := by
    rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_sup]
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hc.closure_eq,
      PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, closed.closure_eq]
    exact Set.eq_empty_iff_forall_notMem.mpr (fun x hx ↦ hx.2 (hW hx.1))
  obtain ⟨i, hi, j, hj, total⟩ := Submodule.mem_sup.mp ((I ⊔ J).eq_top_iff_one.mp h)
  refine ⟨j, fun x hx hjx ↦ ?_, fun x hx ↦ ?_⟩
  · have hi' := (PrimeSpectrum.mem_vanishingIdeal _ _).mp hi x hx
    exact x.isPrime.ne_top (x.asIdeal.eq_top_iff_one.mpr (total ▸ x.asIdeal.add_mem hi' hjx))
  · by_contra outside
    exact hx ((PrimeSpectrum.mem_vanishingIdeal W.1ᶜ j).mp hj x outside)

/-- In a quasi-affine scheme over an affine base, a section has an affine
neighborhood inside every open containing its entire image. -/
private theorem affine_neighborhood_of_section {X S : Scheme.{0}} [Scheme.IsQuasiAffine X]
    [IsAffine S] (f : X ⟶ S) (o : S ⟶ X) (section_id : o ≫ f = 𝟙 S)
    (W : X.Opens) (inside : Set.range o ⊆ W.1) :
    ∃ V : X.Opens, IsAffineOpen V ∧ V ≤ W ∧ Set.range o ⊆ V.1 := by
  let a := X.toSpecΓ
  let g := Spec.map f.appTop ≫ S.isoSpec.inv
  let o' := o ≫ a
  have split : o' ≫ g = 𝟙 _ := by
    dsimp only [o',g,a]
    rw [Category.assoc,← Category.assoc X.toSpecΓ,← Scheme.toSpecΓ_naturality,
      Category.assoc,Scheme.toSpecΓ_isoSpec_inv,Category.comp_id,section_id]
  have : IsClosedImmersion (o' ≫ g) := split ▸ inferInstanceAs (IsClosedImmersion (𝟙 S))
  have : IsClosedImmersion o' := IsClosedImmersion.of_comp o' g
  obtain ⟨c,cover,le⟩ := exists_basicOpen_closed _ o'.isClosedEmbedding.isClosed_range
    (a ''ᵁ W) (fun _ ⟨x,hx⟩ ↦ hx ▸ ⟨o x,inside ⟨x,rfl⟩,rfl⟩)
  let V := a ⁻¹ᵁ PrimeSpectrum.basicOpen c
  refine ⟨V,(IsAffineOpen.Spec_basicOpen c).preimage_of_isOpenImmersion a
    (le.trans (a.image_le_opensRange W)),?_,?_⟩
  · rw [← a.preimage_image_eq W]
    exact fun _ hx ↦ le hx
  · rintro _ ⟨x,rfl⟩
    exact cover ⟨x,rfl⟩

/-- Every prescribed neighborhood of the full zero section of the physical
group contains an affine open through that entire section over the integers. -/
theorem physicalIntegralModel_affineOrigin (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let D := M.stage.principal
    let z := (D.model M.stage.parallelogram).origin
    ∀ W : D.group.left.Opens, Set.range z ⊆ W.1 →
      ∃ V : D.group.left.Opens, IsAffineOpen V ∧ V ≤ W ∧ Set.range z ⊆ V.1 := by
  intro M D z W hW
  obtain ⟨U,t,ht,w,_,hw,_,_⟩ := physicalIntegralModel_arithmeticOriginFrame P s
  have : Scheme.IsQuasiAffine (U : Scheme) := physicalIntegralModel_quasiAffine_frame P s U hw
  let f := U.ι ≫ D.group.hom
  have split : t ≫ f = 𝟙 _ := by
    rw [← Category.assoc,ht]
    exact (0 : Over.mk (𝟙 _) ⟶ D.group).w
  have inside : Set.range t ⊆ (U.ι ⁻¹ᵁ W).1 := by
    rintro _ ⟨x,rfl⟩
    exact hW ⟨x,congrArg (fun q : Spec (of (𝓞 M.F)) ⟶ D.group.left ↦ q x) ht.symm⟩
  obtain ⟨H,aff,le,hit⟩ := affine_neighborhood_of_section f t split _ inside
  refine ⟨U.ι ''ᵁ H,aff.image_of_isOpenImmersion U.ι,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact le hy
  · rintro _ ⟨x,rfl⟩
    exact ⟨t x,hit ⟨x,rfl⟩,congrArg (fun q : Spec (of (𝓞 M.F)) ⟶ D.group.left ↦ q x) ht⟩

/-- After one finite coefficient extension, the signed physical model has
a single affine étale coordinate chart through the entire arithmetic zero.
Its coordinates are restrictions of functions on the pullback of the same
framed open, including above primes dividing the CM discriminant. -/
theorem physicalIntegralModel_affineEtaleOrigin (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let D := M.stage.principal
    let L := D.model M.stage.parallelogram
    ∃ (U : D.group.left.Opens) (z : Spec (of (𝓞 M.F)) ⟶ U) (w : D.chart → PointFn U),
      z ≫ U.ι = L.origin ∧ (D.line.pull U.ι).IsFrame w ∧
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (h : M.F ≤ K),
        ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (j : K ≤ T),
          let g := ringOfIntegersIncl (h.trans j)
          let f := U.ι ≫ D.group.hom
          let X := pullback f (specMap g)
          let π := pullback.fst f (specMap g)
          let f' := pullback.snd f (specMap g)
          ∃ (o : Spec (of (𝓞 T)) ⟶ X) (b : P.Φ s → Γ(X,⊤)) (V : X.Opens),
            o ≫ π = specMap g ≫ z ∧ o ≫ f' = 𝟙 _ ∧ IsAffineOpen V ∧ LandsIn o V ∧
            IsEtaleChart f' V (fun i ↦ X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (b i)) := by
  intro M D L
  obtain ⟨U,z,w,hz,frame,K,nf,h,charts⟩ := physicalIntegralModel_etaleRows_allPlaces P s
  refine ⟨U,z,w,hz,frame,K,nf,h,?_⟩
  intro T _ j g f X π f'
  obtain ⟨o,b,left,right,places⟩ := charts T j
  have : Scheme.IsQuasiAffine (U : Scheme) := physicalIntegralModel_quasiAffine_frame P s U frame
  have : IsAffineHom π := isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f (specMap g)).flip (inferInstanceAs (IsAffineHom (specMap g)))
  have : Scheme.IsQuasiAffine X := Scheme.IsQuasiAffine.of_isAffineHom π
  have around (t : Spec (of (𝓞 T))) : ∃ W : X.Opens, o t ∈ W ∧
      IsEtaleChart f' W (fun i ↦ X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (b i)) := by
    obtain ⟨p,hp,pl,v,hv⟩ := exists_integralBase_preimage T t
    obtain ⟨W,hit,et⟩ := places p
    refine ⟨W,?_,et⟩
    rw [← hv]
    exact hit (TopologicalSpace.Opens.mem_top v)
  choose W hit et using around
  let N := ⨆ t, W t
  obtain ⟨V,aff,le,land⟩ := affine_neighborhood_of_section f' o right N
    (fun _ ⟨x,hx⟩ ↦ hx ▸ TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hit x⟩)
  refine ⟨o,b,V,left,right,aff,fun x _ ↦ land ⟨x,rfl⟩,?_⟩
  apply chart_on_affine_of_local f' b V aff
  intro x hx
  obtain ⟨t,ht⟩ := TopologicalSpace.Opens.mem_iSup.mp (le hx)
  exact ⟨W t,ht,et t⟩

/-- Transport chart coordinates along an open immersion by the isomorphism
on sections of the image open. -/
private theorem chart_image {X Y S : Scheme.{0}} {I : Type} (a : X ⟶ Y) [IsOpenImmersion a]
    (f : Y ⟶ S) {V : X.Opens} (z : I → Γ(X,V)) (et : IsEtaleChart (a ≫ f) V z) :
    IsEtaleChart f (a ''ᵁ V) (fun i ↦ (a.appIso V).inv (z i)) := by
  have split {C : CommRingCat} (x : Spec C ⟶ Y) (hit : LandsIn x (a ''ᵁ V)) :
      ∃ u : Spec C ⟶ X, u ≫ a = x ∧ LandsIn u V := by
    have range : Set.range x ⊆ Set.range a := by
      rintro _ ⟨c,rfl⟩
      obtain ⟨v,_,hv⟩ := hit (TopologicalSpace.Opens.mem_top c)
      exact ⟨v,hv⟩
    let u := IsOpenImmersion.lift a x range
    have hu : u ≫ a = x := IsOpenImmersion.lift_fac ..
    refine ⟨u,hu,?_⟩
    rw [← a.preimage_image_eq V,landsIn_preimage,hu]
    exact hit
  have read {C : CommRingCat} {u : Spec C ⟶ X} (hit : LandsIn u V) (i : I) :
      ofSection ((a.appIso V).inv (z i)) C (u ≫ a) = ofSection (z i) C u := by
    rw [← ofSection_appLE a (a.preimage_image_eq V).ge _ hit,← a.appIso_hom',Iso.inv_hom_id_apply]
  intro C D ψ hp t x l hx hf hl
  obtain ⟨u,hu,hit⟩ := split x hx
  obtain ⟨v,⟨red,coord⟩,uniq⟩ := et (t := t) u l hit (by rwa [← Category.assoc,hu])
    (funext fun i ↦ (congrFun hl i).trans (hu ▸ read hit i))
  have hv : LandsIn v.left V := hp.landsIn_of_comp (red ▸ hit)
  let y : Over.mk t ⟶ Over.mk f := Over.homMk (v.left ≫ a) ((Category.assoc ..).trans v.w)
  refine ⟨y,⟨(Category.assoc ..).symm.trans ((congrArg (· ≫ a) red).trans hu),
    funext fun i ↦ (read hv i).trans (congrFun coord i)⟩,?_⟩
  intro y' hy'
  have hy : LandsIn y'.left (a ''ᵁ V) := hp.landsIn_of_comp (hy'.1 ▸ hx)
  obtain ⟨u',hu',hit'⟩ := split y'.left hy
  let v' : Over.mk t ⟶ Over.mk (a ≫ f) := Over.homMk u' (((Category.assoc ..).symm.trans (congrArg (· ≫ f) hu')).trans y'.w)
  have same := uniq v' ⟨(cancel_mono a).mp (by change (Spec.map ψ ≫ u') ≫ a = u ≫ a; rw [Category.assoc,hu',hy'.1,hu]),
    funext fun i ↦ (read hit' i).symm.trans (hu'.symm ▸ congrFun hy'.2 i)⟩
  exact Over.OverMorphism.ext (hu'.symm.trans (congrArg (· ≫ a) (congrArg Over.Hom.left same)))

/-- Transfer the chart from the framed open pullback to the actual Cartesian
group. It may be shrunk inside any prescribed neighborhood of the section. -/
private theorem affineChart_on_cartesianGroup {A B S T : Scheme.{0}} [IsAffine T]
    (f : A ⟶ S) (g : T ⟶ S) (p : B ⟶ A) (q : B ⟶ T) (H : IsPullback p q f g)
    (o : T ⟶ B) (oq : o ≫ q = 𝟙 _) {U : A.Opens} [Scheme.IsQuasiAffine (U : Scheme)]
    [IsAffineHom g] {I : Type} (u : T ⟶ pullback (U.ι ≫ f) g)
    (up : u ≫ pullback.fst _ _ ≫ U.ι = o ≫ p) (uq : u ≫ pullback.snd _ _ = 𝟙 _)
    {V : (pullback (U.ι ≫ f) g).Opens} (z : I → Γ(pullback (U.ι ≫ f) g,V))
    (land : LandsIn u V) (et : IsEtaleChart (pullback.snd (U.ι ≫ f) g) V z)
    (N : B.Opens) (hN : LandsIn o N) :
    ∃ (W : B.Opens) (v : I → Γ(B,W)),
      IsAffineOpen W ∧ W ≤ N ∧ LandsIn o W ∧ IsEtaleChart q W v := by
  let X := pullback (U.ι ≫ f) g
  let π := pullback.fst (U.ι ≫ f) g
  let t := pullback.snd (U.ι ≫ f) g
  let inc := pullback.map (U.ι ≫ f) g f g U.ι (𝟙 _) (𝟙 _)
    (Category.comp_id _) ((Category.comp_id g).trans (Category.id_comp g).symm)
  let a := inc ≫ H.isoPullback.inv
  have : IsOpenImmersion inc := Scheme.pullback_map_isOpenImmersion ..
  have : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (inc ≫ H.isoPullback.inv))
  have ap : a ≫ p = π ≫ U.ι := by
    rw [show a = inc ≫ H.isoPullback.inv from rfl,Category.assoc,H.isoPullback_inv_fst]
    exact pullback.lift_fst ..
  have aq : a ≫ q = t := by
    rw [show a = inc ≫ H.isoPullback.inv from rfl,Category.assoc,H.isoPullback_inv_snd]
    exact (pullback.lift_snd ..).trans (Category.comp_id t)
  have ua : u ≫ a = o := H.hom_ext (by rw [Category.assoc,ap,up]) (by rw [Category.assoc,aq,uq,oq])
  have : IsAffineHom π := isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback (U.ι ≫ f) g).flip inferInstance
  have : Scheme.IsQuasiAffine X := Scheme.IsQuasiAffine.of_isAffineHom π
  have inside : Set.range u ⊆ (V ⊓ a ⁻¹ᵁ N).1 := by
    rintro _ ⟨v,rfl⟩
    exact ⟨land (TopologicalSpace.Opens.mem_top v),
      (landsIn_preimage.mpr (ua.symm ▸ hN) : LandsIn u (a ⁻¹ᵁ N)) (TopologicalSpace.Opens.mem_top v)⟩
  obtain ⟨W,affW,le,hit⟩ := affine_neighborhood_of_section t u uq (V ⊓ a ⁻¹ᵁ N) inside
  have etW := IsEtaleChart.mono (le.trans inf_le_left) et
  have source : IsEtaleChart (a ≫ q) W _ := aq.symm ▸ (show IsEtaleChart t W _ from etW)
  refine ⟨a ''ᵁ W,_,affW.image_of_isOpenImmersion a,?_,?_,chart_image a q _ source⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (le hv).2
  · rw [← ua]
    exact fun v _ ↦ ⟨u v,hit ⟨v,rfl⟩,rfl⟩

open New.Variety in
open scoped MonoidalCategory in
/-- On the receiver's canonical overfield stage, the actual arithmetic origin
has an affine étale chart inside every prescribed neighborhood of the entire
zero section. -/
theorem _root_.ERH.canonicalCMStageOver_affineEtaleOrigin (P : Parameters k) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (h : canonicalCMStageField P s ≤ K),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (j : K ≤ T),
        let B := canonicalCMStageOver P s T (h.trans j)
        let o := (0 : Over.mk (𝟙 _) ⟶ B.principal.group).left
        ∀ N : B.principal.group.left.Opens, LandsIn o N →
          ∃ (V : B.principal.group.left.Opens) (z : P.Φ s → Γ(B.principal.group.left,V)),
            IsAffineOpen V ∧ V ≤ N ∧ LandsIn o V ∧ IsEtaleChart B.principal.group.hom V z := by
  obtain ⟨U,z,w,hz,frame,K,nf,h,charts⟩ := physicalIntegralModel_affineEtaleOrigin P s
  refine ⟨K,nf,h,?_⟩
  intro T _ j B o N hN
  let A := canonicalCMStage P s
  let := A.action
  let := B.action
  let g := specMap (ringOfIntegersIncl (h.trans j))
  obtain ⟨p,_,cart,_,_,_⟩ := canonicalCMStageOver_chartFrame P s T (h.trans j)
  have H : IsPullback p.left B.principal.group.hom A.principal.group.hom g := cart.isPullback
  have zero : o ≫ p.left = g ≫ (0 : Over.mk (𝟙 _) ⟶ A.principal.group).left := by
    have pushed := congrArg CommaMorphism.left (cart.push_zero (u := 𝟙 _) (Category.id_comp g))
    exact pushed.trans (New.Arakelov.comp_zeroSection _).symm
  obtain ⟨u,b,V,left,right,_,land,et⟩ := charts T j
  have : Scheme.IsQuasiAffine (U : Scheme) := physicalIntegralModel_quasiAffine_frame P s U frame
  exact affineChart_on_cartesianGroup (physicalIntegralModel P s).stage.principal.group.hom g
    p.left B.principal.group.hom H
    o (0 : Over.mk (𝟙 _) ⟶ B.principal.group).w (U := U) u
    ((Category.assoc ..).symm.trans ((congrArg (· ≫ U.ι) left).trans
      ((Category.assoc ..).trans ((congrArg (g ≫ ·) hz).trans zero.symm))))
    right _ land et N hN

open New.MarkedFrame New.Variety New.ModelDescent in
open scoped MonoidalCategory in
/-- The marked formal exponential on the canonical overfield stage is defined
over that coefficient field to every order, with the prescribed primitive
period scales. -/
theorem _root_.ERH.canonicalCMStageOver_primitiveFormalPoint (P : Parameters k) (s : ℕ)
    (T : IntermediateField ℚ ℂ) [NumberField T] (h : canonicalCMStageField P s ≤ T) :
    let B := canonicalCMStageOver P s T h
    let a := (physicalPrimitiveCoordinates P s).scale
    ∃ y : Spec (of (MvPowerSeries (P.Φ s × Unit) T)) ⟶ B.principal.group.left,
      y ≫ B.principal.group.hom = specMap (MvPowerSeries.C.comp (algebraMap (𝓞 T) T)) ∧
      specMap constantCoeff ≫ y = genericBase T ≫ (0 : Over.mk (𝟙 _) ⟶ B.principal.group).left ∧
      specMap (MvPowerSeries.map T.val.toRingHom) ≫ y = originTaylorPoint B.chart a := by
  intro B a
  let A := canonicalCMStage P s
  let F := canonicalCMStageField P s
  let I := P.Φ s × Unit
  let j := (IntermediateField.inclusion h).toRingHom
  let g := ringOfIntegersIncl h
  let := A.action
  let := B.action
  obtain ⟨p,_,cart,_,mark,_⟩ := canonicalCMStageOver_chartFrame P s T h
  have H : IsPullback p.left B.principal.group.hom A.principal.group.hom (specMap g) := cart.isPullback
  let cF := (MvPowerSeries.C (σ := I)).comp (algebraMap (𝓞 F) F)
  let cT := (MvPowerSeries.C (σ := I)).comp (algebraMap (𝓞 T) T)
  let m := MvPowerSeries.map (σ := I) j
  obtain ⟨x,base,atZero,tay⟩ := physicalIntegralModel_formalPoint P s
  change Spec (of (MvPowerSeries I F)) ⟶ A.principal.group.left at x
  change x ≫ A.principal.group.hom = specMap cF at base
  change specMap constantCoeff ≫ x = genericBase F ≫ (0 : Over.mk (𝟙 _) ⟶ A.principal.group).left at atZero
  have xb : (specMap m ≫ x) ≫ A.principal.group.hom = specMap cT ≫ specMap g := by
    rw [Category.assoc,base]
    exact (spMap_comp_eq (h := cT.comp g) (RingHom.ext fun r ↦ MvPowerSeries.map_C j _)).trans
      (spMap_comp_eq rfl).symm
  let y := H.lift (specMap m ≫ x) (specMap cT) xb
  have yp : y ≫ p.left = specMap m ≫ x := H.lift_fst ..
  have yq : y ≫ B.principal.group.hom = specMap cT := H.lift_snd ..
  have zero := congrArg CommaMorphism.left (cart.push_zero (u := 𝟙 _) (Category.id_comp (specMap g)))
  have zp : (0 : Over.mk (𝟙 _) ⟶ B.principal.group).left ≫ p.left =
      specMap g ≫ (0 : Over.mk (𝟙 _) ⟶ A.principal.group).left :=
    zero.trans (New.Arakelov.comp_zeroSection _).symm
  refine ⟨y,yq,H.hom_ext ?_ ?_,H.hom_ext ?_ ?_⟩
  · have natural : specMap (constantCoeff (σ := I) (R := T)) ≫ specMap m =
        specMap j ≫ specMap (constantCoeff (σ := I) (R := F)) :=
      (spMap_comp_eq (h := j.comp constantCoeff) (RingHom.ext fun u ↦ constantCoeff_map j u)).trans
        (spMap_comp_eq rfl).symm
    rw [Category.assoc,yp,← Category.assoc,natural,Category.assoc,atZero,Category.assoc,zp]
    rw [← Category.assoc,← Category.assoc]
    exact congrArg (· ≫ _) ((spMap_comp_eq (f := algebraMap (𝓞 F) F) (g := j)
      (h := (algebraMap (𝓞 T) T).comp g) rfl).trans
      (spMap_comp_eq (f := g) (g := algebraMap (𝓞 T) T) rfl).symm)
  · rw [Category.assoc,yq,Category.assoc,(0 : Over.mk (𝟙 _) ⟶ B.principal.group).w]
    change _ = genericBase T ≫ 𝟙 _
    rw [Category.comp_id]
    exact spMap_comp_eq (RingHom.ext fun r ↦ constantCoeff_C (σ := I) ((algebraMap (𝓞 T) T) r))
  · have fstPoint := (isTaylorPoint_originTaylorPoint B.chart a).comp_hom p.left
    rw [show (fun v : I → ℂ ↦ B.chart.point ((fun i ↦ a i.1) * v) ≫ p.left) =
      (fun v ↦ A.chart.point ((fun i ↦ a i.1) * v)) from funext fun v ↦ mark _] at fstPoint
    have eqn : originTaylorPoint B.chart a ≫ p.left =
        specMap (MvPowerSeries.map F.val.toRingHom) ≫ x := fstPoint.unique tay
    rw [Category.assoc,yp,← Category.assoc]
    apply Eq.trans _ eqn.symm
    exact congrArg (· ≫ x) (spMap_comp_eq (RingHom.ext fun u ↦ MvPowerSeries.map_map j T.val.toRingHom u))
  · have bp := (isTaylorPoint_originTaylorPoint B.chart a).comp_hom B.principal.group.hom
    have cp : (fun v : I → ℂ ↦ B.chart.point ((fun i ↦ a i.1) * v) ≫ B.principal.group.hom) =
        fun _ ↦ New.Arakelov.complexBase T.val.toRingHom := funext fun v ↦ (B.chart.expMap _).w
    rw [cp] at bp
    have bp' : originTaylorPoint B.chart a ≫ B.principal.group.hom =
        specMap MvPowerSeries.C ≫ New.Arakelov.complexBase T.val.toRingHom := bp.unique (isTaylorPoint_const _)
    erw [Category.assoc,yq,bp']
    exact (spMap_comp_eq (h := MvPowerSeries.C.comp (T.val.toRingHom.comp (algebraMap (𝓞 T) T)))
      (RingHom.ext fun r ↦ MvPowerSeries.map_C T.val.toRingHom _)).trans (spMap_comp_eq rfl).symm

open New.MarkedFrame New.ModelDescent in
/-- The primitive formal point on a coefficient extension projects to the
base change of the primitive formal point on the smaller field. -/
theorem _root_.ERH.canonicalCMStageOver_primitiveFormalPoint_projection
    (P : Parameters k) (s : ℕ) {F T : IntermediateField ℚ ℂ} [NumberField F] [NumberField T]
    (hF : canonicalCMStageField P s ≤ F) (j : F ≤ T) :
    let yF := (canonicalCMStageOver_primitiveFormalPoint P s F hF).choose
    let yT := (canonicalCMStageOver_primitiveFormalPoint P s T (hF.trans j)).choose
    let π := (canonicalCMStageOver_signedPullback_between P s hF j).choose.left
    yT ≫ π = specMap (MvPowerSeries.map (IntermediateField.inclusion j).toRingHom) ≫ yF := by
  intro yF yT π
  let A := canonicalCMStageOver P s F hF
  let B := canonicalCMStageOver P s T (hF.trans j)
  let I := P.Φ s × Unit
  let a := (physicalPrimitiveCoordinates P s).scale
  let incl := (IntermediateField.inclusion j).toRingHom
  let m := MvPowerSeries.map (σ := I) incl
  let cF := (MvPowerSeries.C (σ := I)).comp (algebraMap (𝓞 F) F)
  let cT := (MvPowerSeries.C (σ := I)).comp (algebraMap (𝓞 T) T)
  let sT := MvPowerSeries.map (σ := I) T.val.toRingHom
  let sF := MvPowerSeries.map (σ := I) F.val.toRingHom
  have pF := (canonicalCMStageOver_primitiveFormalPoint P s F hF).choose_spec
  have pT := (canonicalCMStageOver_primitiveFormalPoint P s T (hF.trans j)).choose_spec
  have πbase : π ≫ A.principal.group.hom = B.principal.group.hom ≫ specMap (ringOfIntegersIncl j) :=
    (canonicalCMStageOver_signedPullback_between P s hF j).choose.w
  have equalBase : (yT ≫ π) ≫ A.principal.group.hom = (specMap m ≫ yF) ≫ A.principal.group.hom := by
    have compat : specMap m ≫ specMap cF = specMap cT ≫ specMap (ringOfIntegersIncl j) :=
      (spMap_comp_eq (h := cT.comp (ringOfIntegersIncl j)) (RingHom.ext fun r ↦ MvPowerSeries.map_C incl _)).trans
        (spMap_comp_eq rfl).symm
    exact (Category.assoc yT π _).trans ((congrArg (yT ≫ ·) πbase).trans
      ((Category.assoc yT B.principal.group.hom _).symm.trans
        ((congrArg (· ≫ specMap (ringOfIntegersIncl j)) pT.1).trans
          (compat.symm.trans ((congrArg (specMap m ≫ ·) pF.1).symm.trans (Category.assoc ..).symm)))))
  have inj : Function.Injective sT := fun f g h ↦ MvPowerSeries.ext fun n ↦
    T.val.injective (by simpa only [sT, coeff_map] using congrArg (coeff n) h)
  have : IsSchemeTheoreticallyDominant (specMap sT) := isSchemeTheoreticallyDominant_specMap (ofHom sT) inj
  apply hom_ext_of_dominant A.principal.group.hom equalBase (specMap sT)
  have marked (z : I → ℂ) : B.chart.point z ≫ π = A.chart.point z :=
    (canonicalCMStageOver_signedPullback_between P s hF j).choose_spec.2.2.1 z
  have tay := (isTaylorPoint_originTaylorPoint B.chart a).comp_hom π
  rw [show (fun v : I → ℂ ↦ B.chart.point ((fun i ↦ a i.1) * v) ≫ π) =
    (fun v ↦ A.chart.point ((fun i ↦ a i.1) * v)) from funext fun v ↦ marked _] at tay
  have same := tay.unique (isTaylorPoint_originTaylorPoint A.chart a)
  have rings : specMap sT ≫ specMap m = specMap sF :=
    spMap_comp_eq (RingHom.ext fun u ↦ MvPowerSeries.map_map incl T.val.toRingHom u)
  exact (Category.assoc (specMap sT) yT π).symm.trans
    ((congrArg (· ≫ π) pT.2.2).trans
      (same.trans (pF.2.2.symm.trans
        (((congrArg (· ≫ yF) rings).symm).trans (Category.assoc ..)))))

open New.MarkedFrame in
/-- Every signed section coefficient at the physical formal point is read
over the smaller field, with its original integral chart on the signed projection. -/
theorem _root_.ERH.canonicalCMStageOver_formalSection_pullback
    (P : Parameters k) (s : ℕ) {F T : IntermediateField ℚ ℂ} [NumberField F] [NumberField T]
    (hF : canonicalCMStageField P s ≤ F) (j : F ≤ T) :
    let A := canonicalCMStageOver P s F hF
    let B := canonicalCMStageOver P s T (hF.trans j)
    let yF := (canonicalCMStageOver_primitiveFormalPoint P s F hF).choose
    let yT := (canonicalCMStageOver_primitiveFormalPoint P s T (hF.trans j)).choose
    let π := (canonicalCMStageOver_signedPullback_between P s hF j).choose.left
    ∃ e : B.principal.chart ≃ A.principal.chart,
      (∀ b, B.principal.line.opens b = π ⁻¹ᵁ A.principal.line.opens (e b)) ∧
      ∀ b, LandsIn (0 : Over.mk (𝟙 _) ⟶ A.principal.group).left (A.principal.line.opens (e b)) →
        B.principal.section b _ yT =
          (A.principal.section (e b) _ yF).map (IntermediateField.inclusion j).toRingHom := by
  intro A B yF yT π
  obtain ⟨e, opens, _, section_eq⟩ := (canonicalCMStageOver_signedPullback_between P s hF j).choose_spec.2.2.2
  refine ⟨e, opens, fun b origin ↦ ?_⟩
  let g := A.principal.section (e b)
  let m := MvPowerSeries.map (σ := P.Φ s × Unit) (IntermediateField.inclusion j).toRingHom
  have hit : LandsIn yF (A.principal.line.opens (e b)) :=
    landsIn_of_constantCoeff ((canonicalCMStageOver_primitiveFormalPoint P s F hF).choose_spec.2.1.symm ▸ origin.comp _)
  have natural := A.principal.isSection.1 (e b) (ofHom m) yF hit
  exact (section_eq b _ yT).trans
    ((congrArg (g (of (MvPowerSeries (P.Φ s × Unit) T)))
      (canonicalCMStageOver_primitiveFormalPoint_projection P s hF j)).trans natural)

open New.MarkedFrame in
/-- Evaluation of any regular coordinate through the arithmetic zero gives the
centered Taylor series over the coefficient field, with the receiver's ordering
of the CM axes. -/
theorem _root_.ERH.canonicalCMStageOver_centeredCoordinates (P : Parameters k) (s : ℕ)
    (T : IntermediateField ℚ ℂ) [NumberField T] (h : canonicalCMStageField P s ≤ T) :
    let G := canonicalCMStageOver P s T h
    let a := (physicalPrimitiveCoordinates P s).scale
    ∀ (V : G.principal.group.left.Opens) (z : P.Φ s → Γ(G.principal.group.left,V)),
      LandsIn (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left V →
      ∃ X : P.Φ s → MvPowerSeries (P.Φ s) T, (∀ j, constantCoeff (X j) = 0) ∧
        ∀ j (v : P.Φ s → ℂ),
          alongLine v ((X j).map T.val.toRingHom) = taylorAtZero (fun c : ℂ ↦
            ofSection (z j) _ (G.chart.point (fun y ↦ a y.1 * (c * v y.1))) -
            ofSection (z j) _ (G.chart.point 0)) := by
  intro G a V z hV
  let I := P.Φ s × Unit
  let σ := T.val.toRingHom
  obtain ⟨y,_,base,comp⟩ := canonicalCMStageOver_primitiveFormalPoint P s T h
  have land : LandsIn y V := landsIn_of_constantCoeff (base.symm ▸ hV.comp _)
  have orig : LandsIn (G.chart.point 0) V := G.chart.point_zero.symm ▸ hV.comp _
  let R (j) := rename (Prod.fst : I → P.Φ s) (ofSection (z j) _ y)
  let f (j : P.Φ s) (w : I → ℂ) := ofSection (z j) (of ℂ) (G.chart.point w)
  let d (v : P.Φ s → ℂ) (c : ℂ) (y : I) := a y.1 * (c * v y.1)
  have raw (j) (v : P.Φ s → ℂ) :
      alongLine v ((R j).map σ) = taylorAtZero (fun c ↦ f j (d v c)) := by
    have ev : (ofSection (z j) _ y).map σ = ofSection (z j) _ (originTaylorPoint G.chart a) :=
      (isRegularOn_ofSection (z j) (ofHom (MvPowerSeries.map σ)) y land).symm.trans
        (congrArg (ofSection (z j) _) comp)
    have rr := ((isTaylorPoint_originTaylorPoint G.chart a)
      (U := V) (by simpa only [mul_zero] using orig)).2 _ (isRegularOn_ofSection (z j)) (fun y ↦ v y.1)
    change alongLine v ((rename Prod.fst _).map σ) = _
    rw [← rename_map,ev,alongLine_eq_subst,Cubical.subst_rename Prod.fst
      (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_linearSeries _))]
    exact (alongLine_eq_subst _ _).symm.trans rr
  have origin (j) : σ (constantCoeff (R j)) = f j 0 := by
    have ev := congrArg PowerSeries.constantCoeff (raw j 0)
    rw [constantCoeff_alongLine,constantCoeff_map,constantCoeff_taylorAtZero] at ev
    exact ev.trans (congrArg (f j) (funext fun y ↦ by simp [d]))
  refine ⟨fun j ↦ R j - C (constantCoeff (R j)),fun j ↦ by simp,?_⟩
  intro j v
  have path : AnalyticAt ℂ (d v) 0 := by
    have heq : d v = fun c : ℂ ↦ c • (fun y : I ↦ a y.1 * v y.1) := by
      funext c y
      change _ = c * _
      exact mul_left_comm _ _ _
    rw [heq]
    exact analyticAt_id.smul analyticAt_const
  have an : AnalyticAt ℂ (fun c ↦ f j (d v c)) 0 :=
    (G.chart.holomorphic 0 (isRegularOn_ofSection (z j)) orig).2.comp_of_eq path
      (by ext y; simp [d])
  change alongLine v ((R j - C (constantCoeff (R j))).map σ) =
    taylorAtZero (fun c ↦ f j (d v c) - f j 0)
  have centered : AnalyticAt ℂ (fun c ↦ f j (d v c) - f j 0) 0 := an.sub analyticAt_const
  rw [map_sub,map_C,map_sub,alongLine_C,raw,origin,sub_eq_iff_eq_add,
    ← taylorAtZero_const (f j 0),← taylorAtZero_add centered (analyticAt_const (v := f j 0))]
  apply congrArg taylorAtZero
  funext c
  exact (sub_add_cancel _ _).symm

open New.Variety TrivSqZeroExt in
open scoped MonoidalCategory in
/-- The primitive tangent on each CM axis extends over the integers of every
coefficient overfield, and stays nonzero after reduction at each finite place of the original field. -/
theorem _root_.ERH.canonicalCMStageOver_primitiveResidueJet (P : Parameters k) (s : ℕ)
    (T : IntermediateField ℚ ℂ) [NumberField T] (h : canonicalCMStageField P s ≤ T) (i : P.Φ s) :
    let G := canonicalCMStageOver P s T h
    let v := Pi.single (i, ()) ((physicalPrimitiveCoordinates P s).scale i)
    ∃ y : Over.mk (intDualBase T) ⟶ G.principal.group, IsIntegralTangent G.principal.group y ∧
      IsJet G.chart.point 0 (LinearMap.applyₗ v)
        (specMap (dualMap (T.val.toRingHom.comp (algebraMap (𝓞 T) T))) ≫ y.left) ∧
      ∀ (w : FinPlace (canonicalCMStageField P s)) {D : Type} [Field D] (χ : 𝓞 T →+* D),
        (∀ a, χ (ringOfIntegersIncl h a) = 0 ↔ a ∈ w.asIdeal) → dualRestrict χ rfl y ≠ 0 := by
  intro G v
  let A := canonicalCMStage P s
  let F := canonicalCMStageField P s
  let g := ringOfIntegersIncl h
  let := A.action
  let := G.action
  obtain ⟨p,_,cart,_,mark,_⟩ := canonicalCMStageOver_chartFrame P s T h
  have H : IsPullback p.left G.principal.group.hom A.principal.group.hom (specMap g) := cart.isPullback
  have hb : specMap (dualMap g) ≫ intDualBase F = intDualBase T ≫ specMap g := by
    rw [intDualBase,intDualBase,← Spec.map_comp,← Spec.map_comp,← ofHom_comp,← ofHom_comp,dualMap_comp_inlHom]
  obtain ⟨x,hx,axis,jet⟩ := physicalPrimitiveCoordinates_jets P s i
  change Over.mk (intDualBase F) ⟶ A.principal.group at x
  have inc : dualIncl F = dualMap (algebraMap (𝓞 F) F) := RingHom.ext fun _ ↦ rfl
  have old : IsJet A.chart.point 0 (LinearMap.applyₗ v)
      (specMap (dualMap (F.val.toRingHom.comp (algebraMap (𝓞 F) F))) ≫ x.left) := by
    have split : specMap (dualMap (F.val.toRingHom.comp (algebraMap (𝓞 F) F))) =
        specMap (dualMap F.val.toRingHom) ≫ specMap (dualIncl F) := by
      simp only [inc,specMap,← Spec.map_comp,← ofHom_comp,← dualMap_comp]
    erw [split,Category.assoc]
    exact jet
  obtain ⟨y,hy,_⟩ := cart.existsUnique_push_eq (u := intDualBase T) rfl (dualRestrict g hb x)
  have inf := (cart.isInfinitesimal_push_iff (dualFst (𝓞 T)) rfl y).1 (hy ▸ isInfinitesimal_dualRestrict g hb hx)
  obtain ⟨t,ht⟩ := (G.chart.holomorphic 0).exists_isJet (M := ℂ) (LinearMap.applyₗ v)
  have residue (w : FinPlace F) {D : Type} [Field D] (χ : 𝓞 T →+* D)
      (ker : ∀ a, χ (g a) = 0 ↔ a ∈ w.asIdeal) : dualRestrict χ rfl y ≠ 0 := by
    let M := physicalIntegralModel P s
    let := (physicalIntegralModel P s).stage.action
    let C := physicalPrimitiveCoordinates P s
    have nonzero := primitive_tangent_reduction_ne_zero C.chart M.dimension (i,())
      (fun a ha ↦ (C.saturation _ a).1 ha) hx axis w (χ.comp g) ker
    have base : (specMap (dualMap χ) ≫ intDualBase T) ≫ specMap g =
        specMap (dualMap (χ.comp g)) ≫ intDualBase F := by
      rw [Category.assoc, ← hb, ← Category.assoc]
      simp only [specMap, ← Spec.map_comp, ← ofHom_comp, ← dualMap_comp]
    have image : pushPoint p base (dualRestrict χ rfl y) = dualRestrict (χ.comp g) rfl x := by
      apply Over.OverMorphism.ext
      change (specMap (dualMap χ) ≫ y.left) ≫ p.left = specMap (dualMap (χ.comp g)) ≫ x.left
      have yp : y.left ≫ p.left = specMap (dualMap g) ≫ x.left := congrArg Over.Hom.left hy
      rw [Category.assoc, yp]
      simp only [specMap, ← Spec.map_comp_assoc, ← ofHom_comp, ← dualMap_comp]
    intro vanish
    exact nonzero (image.symm.trans ((congrArg (pushPoint p base) vanish).trans (cart.push_zero base)))
  refine ⟨y,inf,?_,residue⟩
  suffices eqn : t = specMap (dualMap (T.val.toRingHom.comp (algebraMap (𝓞 T) T))) ≫ y.left from eqn ▸ ht
  apply H.hom_ext
  · have yp : y.left ≫ p.left = specMap (dualMap g) ≫ x.left := congrArg Over.Hom.left hy
    rw [Category.assoc,yp,← Spec.map_comp_assoc,← ofHom_comp,← dualMap_comp]
    have projected := ht.comp_hom p.left
    change IsJet (fun w ↦ G.chart.point w ≫ p.left) _ _ _ at projected
    rw [show (fun w ↦ G.chart.point w ≫ p.left) = A.chart.point from funext mark] at projected
    exact projected.unique old
  · have bp (w : P.Φ s × Unit → ℂ) : G.chart.point w ≫ G.principal.group.hom = complexBase T.val.toRingHom :=
      (G.chart.expMap w).w
    erw [ht.comp_base_eq bp,Category.assoc,Over.w y]
    change specMap (inlHom ℂ ℂ) ≫ complexBase T.val.toRingHom =
      specMap (dualMap (T.val.toRingHom.comp (algebraMap (𝓞 T) T))) ≫ intDualBase T
    rw [complexBase,intDualBase,← Spec.map_comp,← Spec.map_comp,← ofHom_comp,← ofHom_comp,dualMap_comp_inlHom]

open New.Variety TrivSqZeroExt in
open scoped MonoidalCategory in
/-- The primitive tangent on each CM axis extends over the integers of every
coefficient overfield, and gives the jet of the canonical marked exponential. -/
theorem _root_.ERH.canonicalCMStageOver_primitiveIntegralJet (P : Parameters k) (s : ℕ)
    (T : IntermediateField ℚ ℂ) [NumberField T] (h : canonicalCMStageField P s ≤ T) (i : P.Φ s) :
    let G := canonicalCMStageOver P s T h
    let v := Pi.single (i, ()) ((physicalPrimitiveCoordinates P s).scale i)
    ∃ y : Over.mk (intDualBase T) ⟶ G.principal.group, IsIntegralTangent G.principal.group y ∧
      IsJet G.chart.point 0 (LinearMap.applyₗ v)
        (specMap (dualMap (T.val.toRingHom.comp (algebraMap (𝓞 T) T))) ≫ y.left) := by
  obtain ⟨y, hy, jet, _⟩ := canonicalCMStageOver_primitiveResidueJet P s T h i
  exact ⟨y, hy, jet⟩

open New.MarkedFrame TrivSqZeroExt in
/-- The linear coefficient of a centered section reading is the value on its
actual integral primitive dual-number point. -/
theorem _root_.ERH.canonicalCMStageOver_linearCoefficient_eq_primitiveJet (P : Parameters k) (s : ℕ)
    (T : IntermediateField ℚ ℂ) [NumberField T] (h : canonicalCMStageField P s ≤ T) :
    let G := canonicalCMStageOver P s T h
    let a := (physicalPrimitiveCoordinates P s).scale
    ∀ (V : G.principal.group.left.Opens) (z : P.Φ s → Γ(G.principal.group.left,V)),
      LandsIn (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left V →
      ∀ X : P.Φ s → MvPowerSeries (P.Φ s) T, (∀ j, constantCoeff (X j) = 0) →
        (∀ j (v : P.Φ s → ℂ), alongLine v ((X j).map T.val.toRingHom) = taylorAtZero (fun c : ℂ ↦
          ofSection (z j) _ (G.chart.point (fun y ↦ a y.1 * (c * v y.1))) - ofSection (z j) _ (G.chart.point 0))) →
        ∀ (j i : P.Φ s) (y : Over.mk (intDualBase T) ⟶ G.principal.group), IsIntegralTangent G.principal.group y →
          IsJet G.chart.point 0 (LinearMap.applyₗ (Pi.single (i, ()) (a i) : P.Φ s × Unit → ℂ))
            (specMap (dualMap (T.val.toRingHom.comp (algebraMap (𝓞 T) T))) ≫ y.left) →
          ((ofSection (z j) _ y.left).snd : T) = coeff (Finsupp.single i 1) (X j) := by
  intro G a V z land X cent read j i y inf jet
  let v : P.Φ s × Unit → ℂ := Pi.single (i, ()) (a i)
  let b := (Pi.single i (1 : ℂ) : P.Φ s → ℂ)
  let g (w) := ofSection (z j) (of ℂ) (G.chart.point w)
  let χ := T.val.toRingHom.comp (algebraMap (𝓞 T) T)
  have orig : LandsIn (G.chart.point 0) V := G.chart.point_zero.symm ▸ land.comp _
  have axis (c : ℂ) : (fun y : P.Φ s × Unit ↦ a y.1 * (c * b y.1)) = c • v := by
    funext ⟨l,⟨⟩⟩
    by_cases e : l = i
    · subst l; simp [b,v,mul_comm]
    · simp [b,v,e]
  have one := congrArg (PowerSeries.coeff 1) (read j b)
  rw [coeff_one_alongLine _ _ (by rw [constantCoeff_map,cent,map_zero]),coeff_taylorAtZero] at one
  have coeffDer : T.val (coeff (Finsupp.single i 1) (X j)) = deriv (fun c : ℂ ↦ g (c • v)) 0 := by
    simp only [axis] at one
    simpa [b,Pi.single_apply,coeff_map,deriv_sub_const,g] using one
  have hit : LandsIn y.left V := by
    apply (inferInstance : IsSqZeroExt (dualFst (𝓞 T))).landsIn_of_comp
    rw [inf.map_comp_left,← comp_zeroSection]
    exact land.comp _
  let u : 𝓞 T := (ofSection (z j) _ y.left).snd
  have eval := (isRegularOn_ofSection (z j) (ofHom (dualMap χ)) y.left hit)
  have square := congrArg TrivSqZeroExt.snd (jet.ofSection_eq orig (z j))
  erw [eval] at square
  have df : χ u = fderiv ℂ g 0 v := by
    refine (snd_dualMap χ _).symm.trans ?_
    simp only [snd_add,snd_inl,snd_inr,zero_add,LinearMap.applyₗ_apply_apply,
      ContinuousLinearMap.coe_coe] at square
    exact square
  have line : HasDerivAt (fun c : ℂ ↦ c • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have an : DifferentiableAt ℂ g 0 := (G.chart.holomorphic 0 (isRegularOn_ofSection (z j)) orig).2.differentiableAt
  exact T.val.injective (df.trans ((an.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (zero_smul ℂ v).symm).deriv.symm.trans coeffDer.symm))

open New.MarkedFrame TrivSqZeroExt in
/-- Every first-order coefficient of a centered reading on this chart belongs
to the ring of integers, including at the ramified primes. -/
theorem _root_.ERH.canonicalCMStageOver_integralLinearCoefficients (P : Parameters k) (s : ℕ)
    (T : IntermediateField ℚ ℂ) [NumberField T] (h : canonicalCMStageField P s ≤ T) :
    let G := canonicalCMStageOver P s T h
    let a := (physicalPrimitiveCoordinates P s).scale
    ∀ (V : G.principal.group.left.Opens) (z : P.Φ s → Γ(G.principal.group.left,V)),
      LandsIn (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left V →
      ∀ X : P.Φ s → MvPowerSeries (P.Φ s) T, (∀ j, constantCoeff (X j) = 0) →
        (∀ j (v : P.Φ s → ℂ), alongLine v ((X j).map T.val.toRingHom) = taylorAtZero (fun c : ℂ ↦
          ofSection (z j) _ (G.chart.point (fun y ↦ a y.1 * (c * v y.1))) - ofSection (z j) _ (G.chart.point 0))) →
        ∀ j i, IsIntegral ℤ (coeff (Finsupp.single i 1) (X j)) := by
  intro G a V z land X cent read j i
  obtain ⟨y,inf,jet⟩ := canonicalCMStageOver_primitiveIntegralJet P s T h i
  have same := canonicalCMStageOver_linearCoefficient_eq_primitiveJet P s T h V z land X cent read j i y inf jet
  exact same ▸ (ofSection (z j) _ y.left).snd.property

open New.MarkedFrame New.Variety TrivSqZeroExt in
/-- At every finite reading, at least one first-order coefficient in each
physical column is a unit. This uses the nonzero residue of that individual
primitive tangent and applies also at ramified places. -/
theorem _root_.ERH.canonicalCMStageOver_primitiveLinearColumn (P : Parameters k) (s : ℕ)
    (T : IntermediateField ℚ ℂ) [NumberField T] (h : canonicalCMStageField P s ≤ T)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let G := canonicalCMStageOver P s T h
    let a := (physicalPrimitiveCoordinates P s).scale
    ∀ (V : G.principal.group.left.Opens) (z : P.Φ s → Γ(G.principal.group.left,V)),
      LandsIn (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left V →
      IsEtaleChart G.principal.group.hom V z →
      ∀ X : P.Φ s → MvPowerSeries (P.Φ s) T, (∀ j, constantCoeff (X j) = 0) →
        (∀ j (v : P.Φ s → ℂ), alongLine v ((X j).map T.val.toRingHom) = taylorAtZero (fun c : ℂ ↦
          ofSection (z j) _ (G.chart.point (fun y ↦ a y.1 * (c * v y.1))) - ofSection (z j) _ (G.chart.point 0))) →
        ∀ i, ∃ j, ‖ιₚ (T.val (coeff (Finsupp.single i 1) (X j)))‖ = 1 := by
  intro G a V z land et X cent read i
  obtain ⟨y, inf, jet, survives⟩ := canonicalCMStageOver_primitiveResidueJet P s T h i
  let F := canonicalCMStageField P s
  let R := embValRing (p := p)
  let ρ : 𝓞 T →+* R := (T.val.toRingHom.comp (algebraMap (𝓞 T) T)).codRestrict
    R.toSubring (norm_ringOfIntegers_le (ιₚ.comp T.val.toRingHom))
  let κ := IsLocalRing.residue R
  let w := placeOfEmb (ιₚ.comp F.val.toRingHom)
  have ker (b : 𝓞 F) : κ (ρ (ringOfIntegersIncl h b)) = 0 ↔ b ∈ w.asIdeal := by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    exact (mem_placeOfEmb (ιₚ.comp F.val.toRingHom) b).symm
  have hit : LandsIn (0 : Over.mk (intDualBase T) ⟶ G.principal.group).left V := by
    rw [← comp_zero_left (A := G.principal.group) (intDualBase T) (Category.comp_id _)]
    exact land.comp _
  obtain ⟨j, nonzero⟩ := exists_tangentCoord_residue_ne_zero inf et hit (κ.comp ρ) rfl
    (survives w (κ.comp ρ) ker)
  have zero : (ofSection (z j) _ (0 : Over.mk (intDualBase T) ⟶ G.principal.group).left).snd = 0 := by
    rw [← comp_zero_left (A := G.principal.group) (intDualBase T) (Category.comp_id _)]
    have eqn := isRegularOn_ofSection (z j) (ofHom (inlHom (𝓞 T) (𝓞 T))) _ land
    exact (congrArg snd eqn).trans (snd_inl _ _)
  rw [tangentCoords, snd_sub, zero, sub_zero] at nonzero
  have unit := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 nonzero
  have norm := isUnit_integer_iff_norm_eq_one.mp (unit.map Parameters.embValRingToValRingCp)
  have co := canonicalCMStageOver_linearCoefficient_eq_primitiveJet P s T h V z land X cent read j i y inf jet
  refine ⟨j, ?_⟩
  rw [← co]
  exact norm

/-- On the distinguished physical stage the actual integral period chart is
dual to its marked scales, with saturated coordinate lines. -/
theorem _root_.ERH.canonicalCMStage_physicalMarkedAxes (P : Parameters k) (s : ℕ) :
    HasPrimitiveMarkedAxes (canonicalCMStage P s) (physicalPrimitiveCoordinates P s).scale := by
  let M := physicalIntegralModel P s
  let C := physicalPrimitiveCoordinates P s
  let := M.stage.action
  let e : P.Φ s ≃ P.Φ s × Unit :=
    ⟨fun i ↦ (i, ()), Prod.fst, fun _ ↦ rfl, fun ⟨_, ()⟩ ↦ rfl⟩
  refine ⟨C.domain, C.coords ∘ e, _, C.chart.reindex e, ?_, ?_⟩
  · intro x
    funext i
    have h := C.differential (fun j ↦ x j.1) (e i)
    have vec : (Matrix.diagonal (fun j : P.Φ s × Unit ↦ C.scale j.1)).mulVec (fun j ↦ x j.1) =
        fun j ↦ C.scale j.1 * x j.1 := by
      funext j
      rw [Matrix.mulVec_diagonal]
    rw [vec] at h
    exact h
  · change ∀ (i : P.Φ s) (y : M.F),
        (Pi.single i y : P.Φ s → M.F) ∈ lieLattice M.stage.principal.group (C.coords ∘ e) ↔
          y ∈ (algebraMap (𝓞 M.F) M.F).range
    intro i y
    let v := y • (Pi.single (e i) 1 : P.Φ s × Unit → M.F)
    let L := LinearEquiv.funCongrLeft M.F M.F e
    have single : L v = Pi.single i y := by
      funext j
      change y * (Pi.single (e i) 1 : P.Φ s × Unit → M.F) (e j) =
        (Pi.single i y : P.Φ s → M.F) j
      by_cases h : j = i
      · subst j
        rw [Pi.single_eq_same, Pi.single_eq_same, mul_one]
      · rw [Pi.single_eq_of_ne (e.injective.ne h), Pi.single_eq_of_ne h, mul_zero]
    rw [lieLattice_reindex]
    have mem : Pi.single i y ∈ (lieLattice M.stage.principal.group C.coords).map
        (L.toLinearMap.restrictScalars (𝓞 M.F)) ↔ v ∈ lieLattice M.stage.principal.group C.coords := by
      constructor
      · rintro ⟨z, hz, hz'⟩
        exact L.injective (hz'.trans single.symm) ▸ hz
      · intro h
        exact ⟨v, h, single⟩
    rw [mem, show v ∈ _ ↔ IsIntegral ℤ y from C.saturation (e i) y]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩

/-- The canonical overfield chart retains the physical period scales on every
marked line, including over the chosen chart field of the joint realization. -/
theorem _root_.ERH.canonicalCMStageOver_physicalMarkedAxes (P : Parameters k) (s : ℕ)
    (T : IntermediateField ℚ ℂ) [NumberField T] (h : canonicalCMStageField P s ≤ T) :
    HasPrimitiveMarkedAxes (canonicalCMStageOver P s T h) (physicalPrimitiveCoordinates P s).scale := by
  let := (canonicalCMStage P s).action
  let := (canonicalCMStageOver P s T h).action
  obtain ⟨π, _, cart, _, pts, _⟩ := canonicalCMStageOver_chartFrame P s T h
  exact (canonicalCMStage_physicalMarkedAxes P s).of_baseChange h
    (canonicalCMStage_powers P s).relativeDimension π cart pts

/-- On the physical upper scales the actual Jacobian of any joint realization
has primitive columns at all primes, in the coordinates of its own model. -/
theorem _root_.ERH.JointStageRealization.hasPrimitiveAxes_of_physicalScales {P : Parameters k} {s : ℕ}
    (J : JointStageRealization P s) (axes : J.model.s_upper = (physicalPrimitiveCoordinates P s).scale) :
    ConjugateAssembly.HasPrimitiveJointAxesAt J := by
  have physical : HasPrimitiveMarkedAxes J.chartStage J.model.s_upper := by
    rw [axes]
    exact canonicalCMStageOver_physicalMarkedAxes P s J.chartField J.le_chartField
  exact ConjugateAssembly.hasPrimitiveJointAxesAt_of_padicPrimitiveColumns J
    (fun p _ _ i τ ↦ J.coeff_linear_X_integral_of_hasPrimitiveMarkedAxes physical p i τ)
    (fun p _ _ τ ↦ J.exists_col_norm_eq_one_of_hasPrimitiveMarkedAxes physical p τ)

open New.MarkedFrame New.Variety TrivSqZeroExt in
open scoped MonoidalCategory in
/-- At every place unramified in the CM field, the primitive axes give a
unimodular linear term in *any* étale coordinates through the arithmetic
origin of the canonical stage. -/
theorem _root_.ERH.canonicalCMStageOver_unramifiedLinearMatrix (P : Parameters k) (s : ℕ)
    (T : IntermediateField ℚ ℂ) [NumberField T] (h : canonicalCMStageField P s ≤ T)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (unram : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    let G := canonicalCMStageOver P s T h
    let a := (physicalPrimitiveCoordinates P s).scale
    ∀ (V : G.principal.group.left.Opens) (z : P.Φ s → Γ(G.principal.group.left,V)),
      LandsIn (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left V →
      IsEtaleChart G.principal.group.hom V z →
      ∀ X : P.Φ s → MvPowerSeries (P.Φ s) T, (∀ j, constantCoeff (X j) = 0) →
        (∀ j (v : P.Φ s → ℂ), alongLine v ((X j).map T.val.toRingHom) = taylorAtZero (fun c : ℂ ↦
          ofSection (z j) _ (G.chart.point (fun y ↦ a y.1 * (c * v y.1))) - ofSection (z j) _ (G.chart.point 0))) →
        ‖ιₚ (T.val (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (X i)).det)‖ = 1 := by
  intro G a V z land et X cent read
  let F := canonicalCMStageField P s
  let A := canonicalCMStage P s
  let R := embValRing (p := p)
  let σ := T.val.toRingHom.comp (algebraMap (𝓞 T) T)
  let ρ : 𝓞 T →+* R := σ.codRestrict R.toSubring (norm_ringOfIntegers_le (ιₚ.comp T.val.toRingHom))
  let g := ringOfIntegersIncl h
  let := A.action
  let := G.action
  obtain ⟨π,_,cart,_,mark,_⟩ := canonicalCMStageOver_chartFrame P s T h
  let o := (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left
  let u := specMap ρ ≫ o
  have oz : o ≫ π.left = specMap g ≫ zeroSection A.principal.group :=
    (congrArg Over.Hom.left (cart.push_zero (u := 𝟙 _) (Category.id_comp (specMap g)))).trans (comp_zeroSection _).symm
  choose Y inf jet using canonicalCMStageOver_primitiveIntegralJet P s T h
  let y (i : P.Φ s) := specMap (dualMap ρ) ≫ (Y i).left
  have red (i) : sqZeroReduction (𝓞 T) (𝓞 T) ≫ (Y i).left = o := by
    have base : sqZeroReduction (𝓞 T) (𝓞 T) ≫ intDualBase T = 𝟙 _ := by
      rw [sqZeroReduction,specMap,intDualBase,← Spec.map_comp]
      exact (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))).trans (Spec.map_id _)
    rw [(inf i).map_comp_left,← comp_zeroSection,base,Category.id_comp]
  have based (i) : sqZeroReduction R R ≫ y i = u := by
    have eqn : sqZeroReduction R R ≫ specMap (dualMap ρ) = specMap ρ ≫ sqZeroReduction (𝓞 T) (𝓞 T) := by
      simp only [sqZeroReduction,specMap,← Spec.map_comp,← ofHom_comp,fstHom_comp_dualMap]
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ (Y i).left) eqn).trans
      ((Category.assoc ..).trans (congrArg (specMap ρ ≫ ·) (red i))))
  have overBase (i) : y i ≫ G.principal.group.hom = specMap (inlHom R R) ≫ u ≫ G.principal.group.hom := by
    dsimp only [y,u]
    rw [Category.assoc,Over.w,Category.assoc,show o ≫ G.principal.group.hom = 𝟙 _ from (0 : Over.mk (𝟙 _) ⟶ G.principal.group).w]
    change specMap (dualMap ρ) ≫ intDualBase T = specMap (inlHom R R) ≫ specMap ρ ≫ 𝟙 _
    rw [Category.comp_id]
    simp only [intDualBase,specMap,← Spec.map_comp,← ofHom_comp,dualMap_comp_inlHom]
  obtain ⟨W,b,B,hW,_,unit,der⟩ := physicalPrimitive_placeJacobian P s p unram
  let η := Fintype.equivFin (P.Φ s)
  have atZero : u ≫ π.left = (0 : Over.mk (integralBase F.val.toRingHom p) ⟶ A.principal.group).left := by
    change (specMap ρ ≫ o) ≫ π.left = _
    rw [Category.assoc,oz,← Category.assoc,← comp_zeroSection]
    exact congrArg (· ≫ _) (New.ModelDescent.spMap_comp_eq (h := ρ.comp g) rfl)
  have loc : LandsIn (u ≫ π.left) W := atZero ▸ hW
  have origin : LandsIn (A.chart.point 0) W := by
    rw [A.chart.point_zero]
    have eqn : specMap R.subtype ≫ integralBase F.val.toRingHom p = complexBase F.val.toRingHom :=
      (Spec.map_comp _ _).symm
    rw [← eqn,Category.assoc,comp_zeroSection]
    exact hW.comp _
  have rows (l i : P.Φ s) : (ofSection (b (η l)) _ (y i ≫ π.left)).snd = B (η l) (η i) := by
    have hit : LandsIn (y i ≫ π.left) W := (isSqZeroExt_fstHom (R := R) (M := R)).landsIn_of_comp
      (by change LandsIn (sqZeroReduction R R ≫ y i ≫ π.left) W; rw [← Category.assoc,based]; exact loc)
    have nat := isRegularOn_ofSection (b (η l)) (ofHom (dualMap R.subtype)) _ hit
    have mapped := (jet i).comp_hom π.left
    change IsJet (fun w ↦ G.chart.point w ≫ π.left) _ _ _ at mapped
    rw [show (fun w ↦ G.chart.point w ≫ π.left) = A.chart.point from funext mark] at mapped
    have compare : specMap (dualMap R.subtype) ≫ y i ≫ π.left = (specMap (dualMap σ) ≫ (Y i).left) ≫ π.left := by
      simp only [y,Category.assoc,specMap,← Spec.map_comp_assoc,← ofHom_comp,← dualMap_comp]
      rfl
    have e := nat.symm.trans ((congrArg (ofSection (b (η l)) (of (TrivSqZeroExt ℂ ℂ))) compare).trans
      (mapped.ofSection_eq origin (b (η l))))
    have rr := congrArg snd e
    simp only [snd_add,snd_inl,snd_inr,zero_add,LinearMap.applyₗ_apply_apply,ContinuousLinearMap.coe_coe] at rr
    apply Subtype.val_injective
    refine (snd_dualMap R.subtype _).symm.trans (rr.trans ?_)
    let M := physicalIntegralModel P s
    let c := ((Over.mapPullbackAdj (complexBase M.F.val.toRingHom)).counit.app M.stage.principal.group).left
    have expr (w : P.Φ s × Unit → ℂ) : A.chart.point w = atGeneric M.stage.uniformisation.expMap w ≫ c :=
      complexPointEquiv_left _ _
    exact (congrArg (fun f ↦ fderiv ℂ f 0 (Pi.single (i,()) (a i) : P.Φ s × Unit → ℂ))
      (funext fun w ↦ congrArg (ofSection (b (η l)) (of ℂ)) (expr w))).trans (der (η l) i).symm
  have good : IsUnit (B.submatrix η η) := (Matrix.isUnit_iff_isUnit_det _).mpr
    ((Matrix.det_submatrix_equiv_self η B).symm ▸ (Matrix.isUnit_iff_isUnit_det _).mp unit)
  have rowsEq : (Matrix.of fun i j : P.Φ s ↦ (ofSection (b (η i)) _ (y j ≫ π.left)).snd) = B.submatrix η η := Matrix.ext rows
  have test := isUnit_jetMatrix_of_etaleChart π.left u y based overBase z (land.comp _) et
    (fun i ↦ b (η i)) loc (rowsEq.symm ▸ good)
  let J := Matrix.of fun j i : P.Φ s ↦ (ofSection (z j) _ (y i)).snd
  have uq := isUnit_integer_iff_norm_eq_one.mp (((Matrix.isUnit_iff_isUnit_det J).mp test).map
    Parameters.embValRingToValRingCp)
  let L := Matrix.of fun j i : P.Φ s ↦ coeff (Finsupp.single i 1) (X j)
  have mat : R.subtype.mapMatrix J = T.val.toRingHom.mapMatrix L := by
    ext j i
    have hit : LandsIn (Y i).left V := (isSqZeroExt_fstHom (R := 𝓞 T) (M := 𝓞 T)).landsIn_of_comp
      ((red i).symm ▸ land)
    have ev := isRegularOn_ofSection (z j) (ofHom (dualMap ρ)) (Y i).left hit
    have co := canonicalCMStageOver_linearCoefficient_eq_primitiveJet P s T h V z land X cent read j i (Y i) (inf i) (jet i)
    change R.subtype (ofSection (z j) _ (y i)).snd = T.val (coeff (Finsupp.single i 1) (X j))
    exact (congrArg R.subtype ((congrArg snd ev).trans (snd_dualMap ρ _))).trans (congrArg T.val co)
  have det : R.subtype J.det = T.val L.det := by
    exact (R.subtype.map_det J).trans ((congrArg Matrix.det mat).trans (T.val.toRingHom.map_det L).symm)
  change ‖ιₚ (T.val L.det)‖ = 1
  rw [← det]
  exact uq

open New.MarkedFrame in
/-- A single affine étale chart on the canonical group through the whole
arithmetic zero, with the descended centered readings of its own coordinates. -/
theorem _root_.ERH.canonicalCMStageOver_affineEtaleCoordinates (P : Parameters k) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (h : canonicalCMStageField P s ≤ K),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (j : K ≤ T),
        let G := canonicalCMStageOver P s T (h.trans j)
        let a := (physicalPrimitiveCoordinates P s).scale
        let o := (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left
        ∀ N : G.principal.group.left.Opens, LandsIn o N →
          ∃ (V : G.principal.group.left.Opens) (z : P.Φ s → Γ(G.principal.group.left,V))
            (X : P.Φ s → MvPowerSeries (P.Φ s) T), IsAffineOpen V ∧ V ≤ N ∧
            LandsIn o V ∧ IsEtaleChart G.principal.group.hom V z ∧ (∀ i, constantCoeff (X i) = 0) ∧
            (∀ i j, IsIntegral ℤ (coeff (Finsupp.single j 1) (X i))) ∧
            IsUnit (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (X i)).det ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], (∀ w : FinPlace (P.E s),
              (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) →
              ‖ιₚ (T.val (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (X i)).det)‖ = 1) ∧
            ∀ i (v : P.Φ s → ℂ), alongLine v ((X i).map T.val.toRingHom) =
              taylorAtZero (fun c : ℂ ↦ ofSection (z i) _ (G.chart.point (fun y ↦ a y.1 * (c * v y.1))) -
                ofSection (z i) _ (G.chart.point 0)) := by
  obtain ⟨K,nf,h,charts⟩ := canonicalCMStageOver_affineEtaleOrigin P s
  refine ⟨K,nf,h,?_⟩
  intro T _ j G a o N hN
  obtain ⟨V,z,aff,sub,land,et⟩ := charts T j N hN
  obtain ⟨X,cent,read⟩ := canonicalCMStageOver_centeredCoordinates P s T (h.trans j) V z land
  have units (p : ℕ) [Fact p.Prime] [PadicPlace p] (unram : ∀ w : FinPlace (P.E s),
      (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :=
    canonicalCMStageOver_unramifiedLinearMatrix P s T (h.trans j) p unram V z land et X cent read
  refine ⟨V,z,X,aff,sub,land,et,cent,
    canonicalCMStageOver_integralLinearCoefficients P s T (h.trans j) V z land X cent read,?_,@units,read⟩
  obtain ⟨p,_,hp,split⟩ := P.exists_gt_prime_splitsCompletely_E s 0
  let : Fact p.Prime := ⟨hp⟩
  let : PadicPlace p := ⟨complexToCp (New.exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
    (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl p)) (algebraMap ℚ ℂ).injective
    (algebraMap ℚ (PadicAlgCl p)).injective).choose⟩
  exact isUnit_iff_ne_zero.mpr fun zero ↦ by
    simpa only [zero,map_zero,norm_zero,zero_ne_one] using units p (fun _ hw ↦ split.ramificationIdx_eq_one hw)

open New.MarkedFrame New.Variety in
open scoped MonoidalCategory in
/-- Descend the physical coordinate and tangent records using the prescribed overfield indices. -/
private theorem jointStageChartData_of_transportedIndex (P : Parameters k) (s : ℕ)
    (i : (canonicalCMStage P s).principal.chart)
    (h0 : LandsIn (0 : Over.mk (𝟙 _) ⟶ (canonicalCMStage P s).principal.group).left
      ((canonicalCMStage P s).principal.line.opens i))
    (idx : ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (j : canonicalCMStageField P s ≤ K),
      (canonicalCMStageOver P s K j).principal.chart)
    (transport : ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (j : canonicalCMStageField P s ≤ K),
      let G := canonicalCMStageOver P s K j
      let A := canonicalCMStage P s
      let l := idx K j
      LandsIn (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left (G.principal.line.opens l) ∧
      ∀ t v : P.Φ s → ℂ,
        taylorAtZero (fun c : ℂ ↦ A.chart.basis (fun y ↦ c * (t y.1 * v y.1)) i / A.chart.basis 0 i) =
          taylorAtZero (fun c : ℂ ↦ G.chart.basis (fun y ↦ t y.1 * (c * v y.1)) l / G.chart.basis 0 l)) :
    ∃ C : JointStageChartData P s, C.i₀ = idx C.chartField C.le_chartField ∧ C.s_upper = (physicalPrimitiveCoordinates P s).scale ∧
      JointStageTangentData P s C ∧ (∀ i j, IsIntegral ℤ (coeff (Finsupp.single j 1) (C.X₀ i))) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
        (∀ d : P.Φ s →₀ ℕ, d.degree < p → ‖ιₚ (C.chartField.val (coeff d C.U₀))‖ ≤ 1) ∧
        ‖ιₚ (C.chartField.val (Matrix.of fun j l : P.Φ s ↦ coeff (Finsupp.single l 1) (C.X₀ j)).det)‖ = 1 := by
  let F := canonicalCMStageField P s
  let A := canonicalCMStage P s
  let a := (physicalPrimitiveCoordinates P s).scale
  have orig : LandsIn (A.chart.point 0) (A.principal.line.opens i) := A.chart.point_zero.symm ▸ h0.comp _
  obtain ⟨U,one,frame⟩ := physicalIntegralModel_primitiveFrameCoordinates P s i orig
  change MvPowerSeries (P.Φ s) F at U
  change (U.map F.val.toRingHom).rename (fun j ↦ (j,())) = (normalizedOriginFrameUnit A.chart a orig).val at frame
  obtain ⟨K,nf,h,charts⟩ := canonicalCMStageOver_affineEtaleCoordinates P s
  let G := canonicalCMStageOver P s K h
  let i₀ := idx K h
  obtain ⟨upstairs,agree⟩ := transport K h
  obtain ⟨V,z,X,aff,sub,land,et,cent,integ,det,unram,coord⟩ :=
    charts K le_rfl (G.principal.line.opens i₀) upstairs
  let inc := (IntermediateField.inclusion h).toRingHom
  let U₀ := U.map inc
  have readU (v : P.Φ s → ℂ) :
      alongLine v (U₀.map K.val.toRingHom) = taylorAtZero (fun c : ℂ ↦
        G.chart.basis (fun y ↦ a y.1 * (c * v y.1)) i₀ / G.chart.basis 0 i₀) := by
    have rr := A.chart.reads_normalizedOriginFrameUnit a orig (fun y ↦ v y.1)
    rw [← frame] at rr
    rw [alongLine_eq_subst,Cubical.subst_rename _
      (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_linearSeries _))] at rr
    have image : U₀.map K.val.toRingHom = U.map F.val.toRingHom := MvPowerSeries.map_map inc K.val.toRingHom U
    exact (congrArg (alongLine v) image).trans (((alongLine_eq_subst v _).trans rr).trans (agree a v))
  let C : JointStageChartData P s := {
    chartField := K, le_chartField := h, s_upper := a, hs_upper := (physicalPrimitiveCoordinates P s).nonzero
    i₀ := i₀, V := V, hV := aff, hV_le := sub, z := z, hz := et, h0_V := land
    U₀ := U₀, hU₀_one := (constantCoeff_map inc U).trans ((congrArg inc one).trans (map_one inc)), hU₀_reads := readU
    X₀ := X, hX₀ := cent, hX_lin := det, hX₀_reads := coord }
  refine ⟨C,rfl,rfl,⟨fun p _ _ _ j l ↦ norm_le_one_of_isIntegral (ιₚ.comp K.val.toRingHom) (integ j l)⟩,integ,?_⟩
  intro p _ _ split
  refine ⟨?_,unram p (fun _ hw ↦ split.ramificationIdx_eq_one hw)⟩
  intro d hd
  let M := physicalIntegralModel P s
  let S := M.stage
  let f := integralBase F.val.toRingHom p
  let q := (Over.mapPullbackAdj f).counit.app S.principal.group
  let B := S.pointedBase p
  let := B.abelian
  let := A.action
  have bc := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A.principal.group) f
  have zero : (0 : Over.mk (𝟙 _) ⟶ B.scheme).left ≫ q.left = f ≫ zeroSection A.principal.group :=
    (congrArg Over.Hom.left (bc.push_zero (u := 𝟙 _) (Category.id_comp f))).trans (comp_zeroSection _).symm
  let emb := (Equiv.prodPUnit (P.Φ s)).symm.toEmbedding
  have hd' : (d.embDomain emb).degree < p := by simpa [Finsupp.embDomain_eq_mapDomain] using hd
  have bound := physicalIntegralModel_splitFrameCoeffsAt P s p split i orig (zero.symm ▸ h0.comp f) (d.embDomain emb) hd'
  rw [coeff_map] at bound
  change ‖ιₚ (coeff (d.embDomain emb) (normalizedOriginFrameUnit A.chart a orig).val)‖ ≤ 1 at bound
  rw [← frame] at bound
  change ‖ιₚ (coeff (d.embDomain emb) ((U.map F.val.toRingHom).rename emb))‖ ≤ 1 at bound
  rw [coeff_embDomain_rename,coeff_map] at bound
  change ‖ιₚ (K.val (coeff d (U.map inc)))‖ ≤ 1
  rw [coeff_map]
  exact bound

open New.MarkedFrame New.Variety in
open scoped MonoidalCategory in
/-- An index of the physical signed line containing the integral zero supplies
the joint receiver's chart and tangent records. The normalized basis and its
split-prime coefficient bounds are taken in that very index. -/
theorem _root_.ERH.jointStageChartData_of_integralOriginIndex (P : Parameters k) (s : ℕ)
    (i : (canonicalCMStage P s).principal.chart)
    (h0 : LandsIn (0 : Over.mk (𝟙 _) ⟶ (canonicalCMStage P s).principal.group).left
      ((canonicalCMStage P s).principal.line.opens i)) :
    ∃ C : JointStageChartData P s, C.s_upper = (physicalPrimitiveCoordinates P s).scale ∧
      JointStageTangentData P s C ∧ (∀ i j, IsIntegral ℤ (coeff (Finsupp.single j 1) (C.X₀ i))) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
        (∀ d : P.Φ s →₀ ℕ, d.degree < p → ‖ιₚ (C.chartField.val (coeff d C.U₀))‖ ≤ 1) ∧
        ‖ιₚ (C.chartField.val (Matrix.of fun j l : P.Φ s ↦ coeff (Finsupp.single l 1) (C.X₀ j)).det)‖ = 1 := by
  let idx (K : IntermediateField ℚ ℂ) [NumberField K] (j : canonicalCMStageField P s ≤ K) :=
    (canonicalCMStageOver_integralOriginFrame P s K j).choose.symm i
  have lift (K : IntermediateField ℚ ℂ) [NumberField K] (j : canonicalCMStageField P s ≤ K) :=
    (canonicalCMStageOver_integralOriginFrame P s K j).choose_spec (idx K j)
  obtain ⟨C,_,properties⟩ := jointStageChartData_of_transportedIndex P s i h0 idx (by
    intro K _ j G A l
    let e := (canonicalCMStageOver_integralOriginFrame P s K j).choose
    have eid : e l = i := e.apply_symm_apply _
    obtain ⟨hit,germ⟩ := lift K j
    change (LandsIn _ _ ↔ LandsIn _ (A.principal.line.opens (e l))) at hit
    refine ⟨hit.mpr (eid.symm ▸ h0),?_⟩
    have origin : LandsIn (A.chart.point 0) (A.principal.line.opens (e l)) := by
      rw [eid,SignedCharts.point_zero]
      exact h0.comp _
    intro t v
    have compare := (germ origin t v).symm
    change taylorAtZero (fun c : ℂ ↦ A.chart.basis (fun y ↦ c * (t y.1 * v y.1)) (e l) / A.chart.basis 0 (e l)) = _ at compare
    rw [eid] at compare
    refine compare.trans (congrArg taylorAtZero ?_)
    funext c
    have args : (fun y : P.Φ s × Unit ↦ c * (t y.1 * v y.1)) = fun y ↦ t y.1 * (c * v y.1) :=
      funext fun y ↦ mul_left_comm _ _ _
    rw [args])
  exact ⟨C,properties⟩

open New.MarkedFrame New.Variety in
open scoped MonoidalCategory in
/-- Joint chart and tangent data on the distinguished integral frame with the physical
primitive axes, exact unit at the origin and split-prime frame coefficient bounds. -/
theorem _root_.ERH.exists_jointStageChartData_physicalOrigin (P : Parameters k) (s : ℕ) :
    ∃ C : JointStageChartData P s,
      C.i₀ = canonicalCMStageOver_originIdx P s C.chartField C.le_chartField ∧ C.stage.chart.basis 0 C.i₀ = 1 ∧
      C.s_upper = (physicalPrimitiveCoordinates P s).scale ∧
      JointStageTangentData P s C ∧ (∀ i j, IsIntegral ℤ (coeff (Finsupp.single j 1) (C.X₀ i))) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
        (∀ d : P.Φ s →₀ ℕ, d.degree < p → ‖ιₚ (C.chartField.val (coeff d C.U₀))‖ ≤ 1) ∧
        ‖ιₚ (C.chartField.val (Matrix.of fun j l : P.Φ s ↦ coeff (Finsupp.single l 1) (C.X₀ j)).det)‖ = 1 := by
  let i := canonicalCMStage_originIdx P s
  obtain ⟨C,index,props⟩ := jointStageChartData_of_transportedIndex P s i
    (canonicalCMStage_originIdx_landsIn P s) (canonicalCMStageOver_originIdx P s) (by
      intro K _ j G A l
      refine ⟨canonicalCMStageOver_originIdx_landsIn P s K j,?_⟩
      intro t v
      have one : A.chart.basis 0 i = 1 := canonicalCMStage_originIdx_basis P s
      have eqn := (canonicalCMStageOver_originIdx_absoluteTaylor P s K j t v).symm
      refine (congrArg taylorAtZero ?_).trans eqn
      funext c
      have args : (fun y : P.Φ s × Unit ↦ c * (t y.1 * v y.1)) = fun y ↦ t y.1 * (c * v y.1) :=
        funext fun y ↦ mul_left_comm _ _ _
      rw [one,div_one,args])
  refine ⟨C,index,?_,props⟩
  rw [index]
  exact (canonicalCMStageOver_originIdx_frame P s C.chartField C.le_chartField).1

/-- On the chosen normalized origin chart at the primitive CM scales, every
coordinate coefficient of degree less than the residue characteristic is integral.
The frame, centered coordinates and determinant satisfy all four split-unit bounds. -/
theorem _root_.ERH.exists_jointStageSplitChart_physicalOrigin (P : Parameters k) (s : ℕ) :
    ∃ C : JointStageChartData P s,
      C.i₀ = canonicalCMStageOver_originIdx P s C.chartField C.le_chartField ∧
      C.stage.chart.basis 0 C.i₀ = 1 ∧ C.s_upper = (physicalPrimitiveCoordinates P s).scale ∧
      JointStageTangentData P s C ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (j : P.Φ s) (d : P.Φ s →₀ ℕ),
        d.degree < p → ‖ιₚ (C.chartField.val (coeff d (C.X₀ j)))‖ ≤ 1) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
        SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀ := by
  obtain ⟨C,idx,basis,axes,tangent,_,bounds⟩ := exists_jointStageChartData_physicalOrigin P s
  have lie (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      ThetaModel.IsIntegralMarkedTangentAt C.stage C.s_upper p := by
    refine C.stage.isIntegralMarkedTangentAt_of_integralTangents C.s_upper ?_ p
    rintro ⟨j,⟨⟩⟩
    rw [axes]
    exact canonicalCMStageOver_primitiveIntegralJet P s C.chartField C.le_chartField j
  exact ⟨C,idx,basis,axes,tangent,fun p _ _ ↦ C.norm_coeff_X₀_le_one p (lie p),
    fun p _ _ split ↦ C.splitUnitAt (lie p) (bounds p split).1 (bounds p split).2⟩

open New.Space New.stdLattice in
/-- The one-copy vacuum with the prescribed scalar of the actual CM stage
has theta norm one at every finite reading. -/
theorem _root_.ERH.physicalOneCopyVacuum_thetaNorm (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] :
    let W := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
    ThetaTori.LatticeForm.thetaNorm (L := realLattice (P.E s) Unit) (fockForm (P.Φ s × Unit))
      (padicPlaceValuation p) (fun z ↦ P.vacuumScale s * entireTheta W.vacElem (fun x ↦ z (x.1, ()))) = 1 := by
  obtain ⟨C,_⟩ := exists_jointStageChartData_physicalOrigin P s
  simpa only [C.principalScalar_eq_vacuumScale] using C.oneCopyVacuum_thetaNorm p

open New.Space in
/-- The scalar in the receiver's coefficient-field chart is the scalar of the
chosen integral generator on the original physical model. -/
theorem _root_.ERH.JointStageChartData.physicalPrincipalScalar {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s) : C.principalScalar = (physicalIntegralModel P s).stage.signedScalar.val :=
  C.principalScalar_eq_vacuumScale.trans (physicalIntegralModel_scalar P s).symm

/-- The normalized physical chart supplies both split-level factory fields. -/
theorem _root_.ERH.JointStageChartData.physicalSplitLevelData {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s)
    (axes : C.s_upper = (physicalPrimitiveCoordinates P s).scale)
    (unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀) :
    JointStageSplitLevelData P s C := by
  refine ⟨fun {p} _ _ ↦ unit p,?_⟩
  intro p _ _ β p₀ p₁ hp₀ hp₁ hne hp s₀ s₁ hn hc 𝔪 hm d hd c hunit
  rw [C.principalScalar_eq_vacuumScale, axes]
  exact physicalIntegralModel_oneCopy_level_lower P s hp₀ hp₁ hne hp s₀ s₁ hn hc 𝔪 hm d hd c hunit.le

/-- Read the split-level data on the same physical chart as the legacy section caller. -/
theorem PhysicalSplitStageReadings.jointSplitLevelData {P : Parameters k} {s : ℕ}
    (_r : PhysicalSplitStageReadings P s) (C : JointStageChartData P s)
    (axes : C.s_upper = (physicalPrimitiveCoordinates P s).scale)
    (unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀) :
    JointStageSplitLevelData P s C :=
  C.physicalSplitLevelData axes unit

/-- Assemble the receiver's existing factory on the common chart, using the
integral image of the physical level sections. -/
def PhysicalSplitStageReadings.jointRealization {P : Parameters k} {s : ℕ}
    (r : PhysicalSplitStageReadings P s) (C : JointStageChartData P s) (tangents : JointStageTangentData P s C)
    (axes : C.s_upper = (physicalPrimitiveCoordinates P s).scale)
    (unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀) : JointStageRealization P s :=
  JointStageRealization.ofFactory C tangents (r.jointSplitLevelData C axes unit)

/-- The axes, scalar and arithmetic origin chart of the selected realization. -/
structure _root_.ERH.JointStageRealization.PhysicalPresentation {P : Parameters k} {s : ℕ}
    (R : JointStageRealization P s) : Prop where
  axes : R.model.s_upper = (physicalPrimitiveCoordinates P s).scale
  scalar : R.model.a = P.vacuumScale s
  originIdx : R.originChartIdx = canonicalCMStageOver_originIdx P s R.chartField R.le_chartField
  chartField_eq : R.chartField = (exists_jointStageSplitChart_physicalOrigin P s).choose.chartField
  originOpen_eq : HEq R.originOpen (exists_jointStageSplitChart_physicalOrigin P s).choose.V
  originCoords_eq : HEq R.originCoords (exists_jointStageSplitChart_physicalOrigin P s).choose.z

private theorem same_origin_index {P : Parameters k} {s : ℕ}
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F]
    {j : canonicalCMStageField P s ≤ K} {h : canonicalCMStageField P s ≤ F}
    {iK : (canonicalCMStageOver P s K j).principal.chart}
    {iF : (canonicalCMStageOver P s F h).principal.chart}
    (fields : K = F) (indices : HEq iK iF)
    (physical : iF = canonicalCMStageOver_originIdx P s F h) :
    iK = canonicalCMStageOver_originIdx P s K j := by
  subst F
  exact (eq_of_heq indices).trans physical

/-- The signed origin chart, its integral tangents and its split-level sections
realize the factory with the original scalar and primitive axes. -/
theorem _root_.ERH.JointStageRealization.exists_physical (P : Parameters k) (s : ℕ) :
    ∃ R : JointStageRealization P s, R.PhysicalPresentation := by
  let C := (exists_jointStageSplitChart_physicalOrigin P s).choose
  obtain ⟨idx,_,axes,tangent,_,unit⟩ := (exists_jointStageSplitChart_physicalOrigin P s).choose_spec
  let level := C.physicalSplitLevelData axes unit
  let R := JointStageRealization.ofFactory C tangent level
  have chosen : R.FactorySelection C := (JointStageRealization.exists_ofFactory C tangent level).choose_spec
  exact ⟨R, chosen.readings.2.1.trans axes, chosen.readings.1.trans C.principalScalar_eq_vacuumScale,
    same_origin_index chosen.chartField_eq chosen.originIdx_eq idx,
    chosen.chartField_eq, chosen.originOpen_eq, chosen.originCoords_eq⟩

/-- The chosen chart index has absolute basis one. Hence the physical unit series
is the Taylor series of the unscaled algebraic frame along every CM direction. -/
theorem _root_.ERH.JointStageRealization.physicalFrame_reading (P : Parameters k) (s : ℕ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := R.chartStage
    G.chart.basis 0 R.originChartIdx = 1 ∧ ∀ v : P.Φ s → ℂ,
      rename (fun _ : P.Φ s ↦ ()) (rescale v (R.model.U.map R.model.K.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          G.chart.basis (fun y ↦ (physicalPrimitiveCoordinates P s).scale y.1 * (c * v y.1)) R.originChartIdx) := by
  intro R G
  have h := (JointStageRealization.exists_physical P s).choose_spec
  have one : G.chart.basis 0 R.originChartIdx = 1 := by
    rw [show R.originChartIdx = _ from h.originIdx]
    exact (canonicalCMStageOver_originIdx_frame P s R.chartField R.le_chartField).1
  refine ⟨one, fun v ↦ ?_⟩
  have u := R.U_reads v
  change _ = taylorAtZero (fun c : ℂ ↦ G.chart.basis
    (fun y ↦ R.model.s_upper y.1 * (c * v y.1)) R.originChartIdx / G.chart.basis 0 R.originChartIdx) at u
  simpa only [one, div_one, show R.model.s_upper = _ from h.axes] using u

open New.MarkedFrame in
/-- The absolute frame of every canonical stage is the same realized unit on
the primitive axes, including over the smallest physical coefficient field. -/
theorem _root_.ERH.JointStageRealization.physicalFrame_over (P : Parameters k) (s : ℕ)
    (T : IntermediateField ℚ ℂ) [NumberField T] (hT : canonicalCMStageField P s ≤ T) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := canonicalCMStageOver P s T hT
    let i := canonicalCMStageOver_originIdx P s T hT
    let a := (physicalPrimitiveCoordinates P s).scale
    ∃ h : LandsIn (G.chart.point 0) (G.principal.line.opens i), G.chart.basis 0 i = 1 ∧
      rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom) =
        originFrameSeries G.chart a h := by
  intro R G i a
  have occ : LandsIn (G.chart.point 0) (G.principal.line.opens i) := by
    rw [SignedCharts.point_zero]
    exact (canonicalCMStageOver_originIdx_landsIn P s T hT).comp _
  have one : G.chart.basis 0 i = 1 := (canonicalCMStageOver_originIdx_frame P s T hT).1
  refine ⟨occ,one,?_⟩
  apply eq_of_forall_alongLine
  intro v
  let w (j : P.Φ s) := v (j, ())
  have line₁ : alongLine v (rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom)) =
      alongLine w (R.model.U.map R.model.K.val.toRingHom) := by
    rw [alongLine_eq_subst, Cubical.subst_rename _
      (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_linearSeries _)), alongLine_eq_subst]
    rfl
  have frame := (JointStageRealization.physicalFrame_reading P s).2 w
  change alongLine w _ = taylorAtZero (fun c : ℂ ↦ R.chartStage.chart.basis
    (fun y ↦ a y.1 * (c * w y.1)) R.originChartIdx) at frame
  rw [show R.originChartIdx = _ from (JointStageRealization.exists_physical P s).choose_spec.originIdx] at frame
  have chart := canonicalCMStageOver_originIdx_absoluteTaylor P s R.chartField R.le_chartField a w
  have model := canonicalCMStageOver_originIdx_absoluteTaylor P s T hT a w
  simp only [(canonicalCMStageOver_originIdx_frame P s R.chartField R.le_chartField).1, div_one] at chart
  simp only [(canonicalCMStageOver_originIdx_frame P s T hT).1, div_one] at model
  let scale (y : P.Φ s × Unit) := a y.1
  have analytic : AnalyticAt ℂ (fun z ↦ G.chart.basis (scale * z) i) 0 :=
    (G.chart.analytic 0 i occ).comp_of_eq ((analyticAt_const (v := scale)).mul analyticAt_id) (mul_zero scale)
  exact line₁.trans (frame.trans (chart.trans (model.symm.trans ((exists_lineTaylor analytic).choose_spec v).symm)))

open New.MarkedFrame in
/-- The frame series over the selected model field is the realized algebraic unit
in the primitive CM coordinates, with the same rigidification as the input chart. -/
theorem _root_.ERH.JointStageRealization.modelStage_physicalFrame (P : Parameters k) (s : ℕ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := R.modelStage
    let i := canonicalCMStageOver_originIdx P s R.model.K R.le_modelK
    let a := (physicalPrimitiveCoordinates P s).scale
    ∃ h : LandsIn (G.chart.point 0) (G.principal.line.opens i), G.chart.basis 0 i = 1 ∧
      rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom) =
        originFrameSeries G.chart a h :=
  let R := (JointStageRealization.exists_physical P s).choose
  JointStageRealization.physicalFrame_over P s R.model.K R.le_modelK

open New.Space in
/-- In the distinguished chart of the joint model, the realized unit times the
regular coefficient of the signed section is its complete marked vacuum jet. -/
theorem _root_.ERH.JointStageRealization.modelStage_physicalVacuumJet (P : Parameters k) (s : ℕ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := R.modelStage
    let i := canonicalCMStageOver_originIdx P s R.model.K R.le_modelK
    let a := (physicalPrimitiveCoordinates P s).scale
    (∀ z, LandsIn (G.chart.point z) (G.principal.line.opens i) →
      G.chart.basis z i * G.principal.section i _ (G.chart.point z) = R.model.F_vac z) ∧
      rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom) *
        G.principal.section i _ (originTaylorPoint G.chart a) =
      P.vacuumScale s • (stdSpace (P.E s) Unit).jetSeriesPi a (stdSpace (P.E s) Unit).vacElem := by
  intro R G i a
  obtain ⟨occ,_,series⟩ := JointStageRealization.modelStage_physicalFrame P s
  refine ⟨fun z hz ↦ (G.chart.sectionFunction_eq G.principal.isSection hz).symm.trans
    (congrFun R.hvac_modelStage z),?_⟩
  change rename _ (R.model.U.map R.model.K.val.toRingHom) = originFrameSeries G.chart a occ at series
  rw [series, ← R.model_a_eq_vacuumScale]
  exact G.chart.originFrame_mul_section_jet a G.principal.isSection R.hvac_modelStage occ

open New.MarkedFrame New.ModelDescent in
/-- A regular function on an affine étale chart through an integral point has
a single power series over the base ring. Every centered formal point evaluates
that series in its own chart coordinates. -/
private theorem integralChartEvaluation {O I : Type} [CommRing O] [Fintype I]
    {A : Over (Spec (of O))} {V : A.left.Opens} (aff : IsAffineOpen V)
    (z : I → Γ(A.left,V)) (et : IsEtaleChart A.hom V z) (o : Spec (of O) ⟶ A.left)
    (base : o ≫ A.hom = 𝟙 _) (atV : LandsIn o V) (g : PointFn A.left) (reg : g.IsRegularOn V)
    (u : Spec (of (MvPowerSeries I O)) ⟶ A.left) (uv : LandsIn u V)
    (ub : u ≫ A.hom = specMap C) (uo : specMap constantCoeff ≫ u = o)
    (uz : ∀ i, ofSection (z i) _ u = C (ofSection (z i) _ o) + MvPowerSeries.X i)
    {B J : Type} [CommRing B] [Fintype J] (α : O →+* B) (y : Spec (of (MvPowerSeries J B)) ⟶ A.left)
    (yb : y ≫ A.hom = specMap ((C (σ := J)).comp α)) (yo : specMap constantCoeff ≫ y = specMap α ≫ o) :
    g _ y = ((g _ u).map α).subst (fun j ↦ ofSection (z j) _ y - C (α (ofSection (z j) _ o))) := by
  let T (j : I) := ofSection (z j) (of (MvPowerSeries J B)) y - C (α (ofSection (z j) _ o))
  have yv : LandsIn y V := ERH.GeometricSuppliers.landsIn_formalPoint_of_constantSection (yo.symm ▸ atV.comp _)
  have tz (j : I) : constantCoeff (T j) = 0 := by
    rw [show T j = _ - _ from rfl, map_sub, constantCoeff_C, sub_eq_zero]
    exact (isRegularOn_ofSection (z j) (ofHom constantCoeff) y yv).symm.trans
      ((congrArg (ofSection (z j) (of B)) yo).trans (isRegularOn_ofSection (z j) (ofHom α) o atV))
  let sub := hasSubst_of_constantCoeff_zero tz
  let ρ : MvPowerSeries I O →+* MvPowerSeries J B := (substAlgHom (R := B) sub).toRingHom.comp (MvPowerSeries.map α)
  have applyρ (F : MvPowerSeries I O) : ρ F = (F.map α).subst T :=
    substAlgHom_apply sub _
  have ρc (r : O) : ρ (C r) = C (α r) := by
    rw [applyρ, map_C, subst_C]
  have ρ0 (F : MvPowerSeries I O) : constantCoeff (ρ F) = α (constantCoeff F) := by
    have zero := constantCoeff_subst_eq_zero sub tz (f := F.map α - C (constantCoeff (F.map α))) (by simp)
    rw [subst_sub sub, subst_C, map_sub, constantCoeff_C, sub_eq_zero, constantCoeff_map] at zero
    simpa only [applyρ] using zero
  have equal : y = specMap ρ ≫ u := by
    have bo : (specMap α ≫ o) ≫ A.hom = specMap α := by rw [Category.assoc,base,Category.comp_id]
    have constants (j : I) : constantCoeff (ofSection (z j) _ y) = ofSection (z j) _ (specMap α ≫ o) :=
      (isRegularOn_ofSection (z j) (ofHom constantCoeff) y yv).symm.trans
        (congrArg (ofSection (z j) (of B)) yo)
    obtain ⟨_, _, uniq⟩ := existsUnique_formalPoint_of_coords aff et (b := ofHom α) bo (atV.comp _)
      (fun j ↦ ofSection (z j) _ y) constants
    refine (uniq _ ⟨yb, yv, fun _ ↦ rfl, yo⟩).trans (uniq _ ⟨?_, uv.comp _, ?_, ?_⟩).symm
    · rw [Category.assoc,ub]
      exact spMap_comp_eq (RingHom.ext ρc)
    · intro j
      rw [isRegularOn_ofSection (z j) (ofHom ρ) u uv,uz]
      change ρ (C _ + MvPowerSeries.X j) = _
      rw [map_add,ρc,applyρ,map_X,subst_X sub]
      dsimp only [T]
      abel
    · rw [← Category.assoc,spMap_comp_eq (h := α.comp (constantCoeff (σ := I))) (RingHom.ext ρ0)]
      rw [← spMap_comp_eq (f := constantCoeff) (g := α) rfl,Category.assoc,uo]
  exact (congrArg (g (of (MvPowerSeries J B))) equal).trans ((reg (ofHom ρ) u uv).trans (applyρ _))

open New.MarkedFrame New.ModelDescent in
/-- In the chart actually installed in the realization, the full centered
coordinate series at the marked point are the model's own parameters. -/
private theorem realizedCoordinates_at_formalPoint {P : Parameters k} {s : ℕ} (R : JointStageRealization P s) :
    let G := R.chartStage
    let y := originTaylorPoint G.chart R.model.s_upper
    let o := (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left
    let α := R.chartField.val.toRingHom.comp (algebraMap (𝓞 R.chartField) R.chartField)
    ∀ j, ofSection (R.originCoords j) _ y - C (α (ofSection (R.originCoords j) _ o)) =
      rename (fun l : P.Φ s ↦ (l, ())) ((R.model.X j).map R.model.K.val.toRingHom) := by
  intro G y o α j
  let t (p : P.Φ s × Unit) := R.model.s_upper p.1
  let f := ofSection (R.originCoords j)
  have reg := isRegularOn_ofSection (R.originCoords j)
  have origin : G.chart.point 0 = specMap α ≫ o := G.chart.point_zero
  have init : f (of ℂ) (G.chart.point 0) = α (f _ o) := origin ▸ reg (ofHom α) o R.origin_landsIn
  have occ : LandsIn (G.chart.point 0) R.originOpen := origin.symm ▸ R.origin_landsIn.comp _
  have pt := isTaylorPoint_originTaylorPoint G.chart R.model.s_upper
  apply eq_of_forall_alongLine
  intro v
  let w (l : P.Φ s) := v (l, ())
  have renamed : alongLine v (rename (fun l : P.Φ s ↦ (l, ())) ((R.model.X j).map R.model.K.val.toRingHom)) =
      alongLine w ((R.model.X j).map R.model.K.val.toRingHom) := by
    rw [alongLine_eq_subst,Cubical.subst_rename _ (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_linearSeries _)),
      alongLine_eq_subst]
    rfl
  let path (c : ℂ) := t * (c • v)
  have zero : path 0 = 0 := by simp [path]
  have line : AnalyticAt ℂ path 0 :=
    (analyticAt_const (v := t)).mul (analyticAt_id.smul (analyticAt_const (v := v)))
  have an := (G.chart.holomorphic 0 reg occ).2.comp_of_eq line zero
  have read := (pt (U := R.originOpen) (by simpa only [mul_zero] using occ)).2 f reg v
  have x := R.X_reads j w
  change alongLine w _ = taylorAtZero (fun c : ℂ ↦ f _ (G.chart.point (path c)) - f _ (G.chart.point 0)) at x
  change alongLine v (f _ y - C (α (f _ o))) = _
  rw [map_sub,alongLine_C,renamed,x,← init,read,sub_eq_iff_eq_add,← taylorAtZero_const]
  refine (congrArg taylorAtZero (funext fun c ↦ (sub_add_cancel _ _).symm)).trans
    (taylorAtZero_add (an.sub analyticAt_const) analyticAt_const)

open New.IntegralSectionJets in
/-- The based jet of the installed affine chart in its given coordinate order. -/
def _root_.ERH.JointStageRealization.integralOriginJet {P : Parameters k} {s : ℕ}
    (R : JointStageRealization P s) (d : ℕ) :
    Over.mk (specMap (algebraMap (𝓞 R.chartField) (JetRing (P.Φ s) (𝓞 R.chartField) d))) ⟶
      R.chartStage.principal.group :=
  (exists_jetTower R.originOpen (R.chartStage.principal.line.opens R.originChartIdx) R.originCoords
    0 R.originCoords_isEtale R.origin_landsIn (R.origin_landsIn.mono R.originOpen_le_line)).choose d

open New.IntegralSectionJets New.LevelPrimeJetImage in
/-- The existing section expansion of the signed generator in the installed
integral jet tower, before changing the coefficient field. -/
def _root_.ERH.JointStageRealization.integralVacuumSectionSeries {P : Parameters k} {s : ℕ}
    (R : JointStageRealization P s) : MvPowerSeries (P.Φ s) (𝓞 R.chartField) :=
  sectionExpansion R.chartStage.principal.line R.originChartIdx R.integralOriginJet
    (R.chartStage.principal.basis ())

open New.IntegralSectionJets New.LevelPrimeJetImage in
private theorem eq_eval_of_seriesOnJet {O I : Type} [CommRing O] [Fintype I]
    {X : Scheme.{0}} {V : X.Opens} {g : PointFn X} (reg : g.IsRegularOn V)
    (u : Spec (of (MvPowerSeries I O)) ⟶ X) (uv : LandsIn u V)
    (H : MvPowerSeries I O)
    (jets : ∀ d, seriesOnJet d H = g _ (specMap (seriesOnJet d) ≫ u)) : H = g _ u := by
  apply MvPowerSeries.ext
  intro n
  have natural : g _ (specMap (seriesOnJet n.degree) ≫ u) = seriesOnJet n.degree (g _ u) :=
    reg (ofHom (seriesOnJet n.degree)) u uv
  exact congrFun ((jetRingCoeffs_seriesOnJet n.degree H).symm.trans
    ((congrArg (jetRingCoeffs n.degree) ((jets n.degree).trans natural)).trans
      (jetRingCoeffs_seriesOnJet n.degree (g _ u)))) ⟨n, le_rfl⟩

open New.MarkedFrame New.ModelDescent New.IntegralSectionJets New.LevelPrimeJetImage in
/-- The coefficient of the signed section on the chosen chart comes from
one series over the whole ring of integers, evaluated at the realized formal
coordinates. Its constant is the value of the integral generator at zero. -/
theorem _root_.ERH.JointStageRealization.chartStage_integralSectionExpansion {P : Parameters k} {s : ℕ}
    (R : JointStageRealization P s) :
    let G := R.chartStage
    let i := R.originChartIdx
    let o := (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left
    let α := R.chartField.val.toRingHom.comp (algebraMap (𝓞 R.chartField) R.chartField)
    let y := originTaylorPoint G.chart R.model.s_upper
    let H := R.integralVacuumSectionSeries
    constantCoeff H = G.principal.section i (of (𝓞 R.chartField)) o ∧
      (∀ d, seriesOnJet d H = G.principal.section i _ (R.integralOriginJet d).left) ∧
      G.principal.section i (of (MvPowerSeries (P.Φ s × Unit) ℂ)) y =
        (H.map α).subst (fun j ↦ rename (fun l : P.Φ s ↦ (l, ())) ((R.model.X j).map R.model.K.val.toRingHom)) := by
  intro G i o α y H
  let origin : Over.mk (𝟙 _) ⟶ G.principal.group := 0
  let g := G.principal.section i
  have reg := (G.principal.isSection.1 i).mono R.originOpen_le_line
  have inside := R.origin_landsIn.mono R.originOpen_le_line
  obtain ⟨tower,u,ht,step,_,uv,_,ub,uo,restrict,uz⟩ :=
    ERH.GeometricSuppliers.exists_formalPoint_of_etaleChart R.originOpen_isAffine R.originCoords origin
      R.originCoords_isEtale R.origin_landsIn inside
  let prescribed := exists_jetTower R.originOpen (G.principal.line.opens i) R.originCoords origin
    R.originCoords_isEtale R.origin_landsIn inside
  have same := prescribedChart_jetTower_eq R.originCoords_isEtale origin tower prescribed.choose
    (fun d ↦ (ht d).1) (ht 0).2.2.1 (prescribed.choose_spec.1 0).2.2.1 step prescribed.choose_spec.2
    (fun d j ↦ ((prescribed.choose_spec.1 d).2.2.2 j).trans ((ht d).2.2.2 j).symm)
  have truncation (d : ℕ) : seriesOnJet d H = g _ (R.integralOriginJet d).left :=
    seriesOnJet_sectionExpansion G.principal.line i R.integralOriginJet
      (fun n ↦ (prescribed.choose_spec.1 n).2.1) prescribed.choose_spec.2 d (G.principal.basis ())
  have atPoint : H = g _ u := by
    apply eq_eval_of_seriesOnJet (g := g) reg u uv H
    intro d
    have h := truncation d
    change seriesOnJet d H = g _ (prescribed.choose d).left at h
    rw [← same, ← restrict d] at h
    exact h
  refine ⟨?_,truncation,?_⟩
  · rw [atPoint]
    exact (reg (ofHom constantCoeff) u uv).symm.trans (congrArg (g (of (𝓞 R.chartField))) uo)
  · have pt := isTaylorPoint_originTaylorPoint G.chart R.model.s_upper
    have zero : specMap constantCoeff ≫ y = specMap α ≫ o := by
      have init : specMap constantCoeff ≫ y = G.chart.point 0 := by
        simpa only [mul_zero] using pt.constantCoeff_comp
      exact init.trans G.chart.point_zero
    have base : y ≫ G.principal.group.hom = specMap ((C (σ := P.Φ s × Unit)).comp α) := by
      have bp := pt.comp_hom G.principal.group.hom
      have c : (fun v : P.Φ s × Unit → ℂ ↦ G.chart.point ((fun l ↦ R.model.s_upper l.1) * v) ≫ G.principal.group.hom) =
          fun _ ↦ specMap α := funext fun v ↦ (G.chart.expMap _).w
      rw [c] at bp
      exact (bp.unique (New.MarkedFrame.isTaylorPoint_const _)).trans (spMap_comp_eq rfl)
    have value := integralChartEvaluation R.originOpen_isAffine R.originCoords R.originCoords_isEtale
      o origin.w R.origin_landsIn g reg u uv ub uo uz α y base zero
    rw [atPoint]
    exact value.trans (congrArg (fun T ↦ ((g _ u).map α).subst T) (funext (realizedCoordinates_at_formalPoint R)))

open New.Space New.MarkedFrame New.ModelDescent New.LevelPrimeJetImage in
/-- On the installed signed origin chart the entire vacuum jet has a single
integral coefficient series in the model's own centered parameters. -/
theorem _root_.ERH.JointStageRealization.physicalVacuum_integralExpansion (P : Parameters k) (s : ℕ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := R.chartStage
    let o := (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left
    let α := R.chartField.val.toRingHom.comp (algebraMap (𝓞 R.chartField) R.chartField)
    let reindex := fun l : P.Φ s ↦ (l, ())
    let H := R.integralVacuumSectionSeries
    constantCoeff H = G.principal.section R.originChartIdx (of (𝓞 R.chartField)) o ∧
      (∀ d, seriesOnJet d H = G.principal.section R.originChartIdx _ (R.integralOriginJet d).left) ∧
      rename reindex (R.model.U.map R.model.K.val.toRingHom) *
          (H.map α).subst (fun j ↦ rename reindex ((R.model.X j).map R.model.K.val.toRingHom)) =
        P.vacuumScale s • (stdSpace (P.E s) Unit).jetSeriesPi
          (physicalPrimitiveCoordinates P s).scale (stdSpace (P.E s) Unit).vacElem := by
  intro R G o α reindex H
  obtain ⟨h0,allJets,sectionValue⟩ := R.chartStage_integralSectionExpansion
  refine ⟨h0,allJets,?_⟩
  have axes : R.model.s_upper = (physicalPrimitiveCoordinates P s).scale :=
    (JointStageRealization.exists_physical P s).choose_spec.axes
  have index : R.originChartIdx = canonicalCMStageOver_originIdx P s R.chartField R.le_chartField :=
    (JointStageRealization.exists_physical P s).choose_spec.originIdx
  rw [axes,index] at sectionValue
  obtain ⟨occ,_,frame⟩ := JointStageRealization.physicalFrame_over P s R.chartField R.le_chartField
  rw [← sectionValue, frame, ← R.model_a_eq_vacuumScale]
  exact G.chart.originFrame_mul_section_jet _ G.principal.isSection R.hvac_chartStage occ

open New.Space New.MarkedFrame New.ModelDescent in
/-- At the distinguished index on every canonical stage, the signed section
evaluated on its primitive formal point reads the same normalized vacuum. -/
private theorem signedCoefficient_reads {P : Parameters k} {s : ℕ}
    (T : IntermediateField ℚ ℂ) [NumberField T] (hT : canonicalCMStageField P s ≤ T) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := canonicalCMStageOver P s T hT
    let i := canonicalCMStageOver_originIdx P s T hT
    let y := (canonicalCMStageOver_primitiveFormalPoint P s T hT).choose
    let a := (physicalPrimitiveCoordinates P s).scale
    rename (fun l : P.Φ s ↦ (l, ())) (R.model.U.map R.model.K.val.toRingHom) *
      (G.principal.section i _ y).map T.val.toRingHom =
      P.vacuumScale s • (stdSpace (P.E s) Unit).jetSeriesPi a (stdSpace (P.E s) Unit).vacElem := by
  intro R G i y a
  obtain ⟨occ,_,basis⟩ := JointStageRealization.physicalFrame_over P s T hT
  have pt := (canonicalCMStageOver_primitiveFormalPoint P s T hT).choose_spec
  have inside : LandsIn y (G.principal.line.opens i) :=
    ERH.GeometricSuppliers.landsIn_formalPoint_of_constantSection
      (pt.2.1.symm ▸ (canonicalCMStageOver_originIdx_landsIn P s T hT).comp _)
  have natural : (G.principal.section i _ y).map T.val.toRingHom =
      G.principal.section i _ (originTaylorPoint G.chart a) :=
    ((G.principal.isSection.1 i) (ofHom (MvPowerSeries.map T.val.toRingHom)) y inside).symm.trans
      (congrArg (G.principal.section i (of (MvPowerSeries (P.Φ s × Unit) ℂ))) pt.2.2)
  rw [basis,natural,← R.model_a_eq_vacuumScale]
  exact G.chart.originFrame_mul_section_jet a G.principal.isSection (R.hvac_over T hT) occ

/-- The coefficient of the distinguished signed section commutes with every
extension of canonical stage fields, before either series is embedded in ℂ. -/
theorem _root_.ERH.canonicalCMStageOver_signedCoefficient_baseChange (P : Parameters k) (s : ℕ)
    {F T : IntermediateField ℚ ℂ} [NumberField F] [NumberField T]
    (hF : canonicalCMStageField P s ≤ F) (j : F ≤ T) :
    let G := canonicalCMStageOver P s F hF
    let G' := canonicalCMStageOver P s T (hF.trans j)
    let i := canonicalCMStageOver_originIdx P s F hF
    let i' := canonicalCMStageOver_originIdx P s T (hF.trans j)
    let y := (canonicalCMStageOver_primitiveFormalPoint P s F hF).choose
    let y' := (canonicalCMStageOver_primitiveFormalPoint P s T (hF.trans j)).choose
    (G.principal.section i _ y).map (IntermediateField.inclusion j).toRingHom = G'.principal.section i' _ y' := by
  intro G G' i i' y y'
  let R := (JointStageRealization.exists_physical P s).choose
  let U := rename (fun l : P.Φ s ↦ (l, ())) (R.model.U.map R.model.K.val.toRingHom)
  have nonzero : U ≠ 0 := by
    have cc : constantCoeff U ≠ 0 := by
      rw [show U = _ from rfl, constantCoeff_rename, constantCoeff_map]
      exact (map_ne_zero _).mpr R.model.hU₀
    exact fun h ↦ cc (h ▸ map_zero _)
  have complexEq : (G.principal.section i _ y).map F.val.toRingHom =
      (G'.principal.section i' _ y').map T.val.toRingHom :=
    mul_left_cancel₀ nonzero ((signedCoefficient_reads F hF).trans (signedCoefficient_reads T (hF.trans j)).symm)
  apply MvPowerSeries.ext
  intro d
  apply T.val.injective
  have incl (v : F) : T.val.toRingHom ((IntermediateField.inclusion j).toRingHom v) =
      F.val.toRingHom v := rfl
  change T.val.toRingHom (MvPowerSeries.coeff d _) = T.val.toRingHom (MvPowerSeries.coeff d _)
  rw [coeff_map, incl]
  simpa only [coeff_map] using congrArg (MvPowerSeries.coeff d) complexEq

open New.MarkedFrame New.ModelDescent in
/-- The coefficient of the algebraic section on the model-field formal point
is the integral chart expansion evaluated in the model's own parameters. -/
theorem _root_.ERH.JointStageRealization.modelStage_signedSectionCoefficient (P : Parameters k) (s : ℕ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := R.modelStage
    let i := canonicalCMStageOver_originIdx P s R.model.K R.le_modelK
    let y := (canonicalCMStageOver_primitiveFormalPoint P s R.model.K R.le_modelK).choose
    let δ := (IntermediateField.inclusion R.chartField_le_modelK).toRingHom.comp
      (algebraMap (𝓞 R.chartField) R.chartField)
    G.principal.section i _ y = (R.integralVacuumSectionSeries.map δ).subst
      (fun j ↦ rename (fun l : P.Φ s ↦ (l, ())) (R.model.X j)) := by
  intro R G i y δ
  let ι := R.model.K.val.toRingHom
  let H := R.integralVacuumSectionSeries
  let reindex := fun l : P.Φ s ↦ (l, ())
  let Z := fun j ↦ rename reindex (R.model.X j)
  let f := G.principal.section i
  have zero (j : P.Φ s) : constantCoeff (Z j) = 0 := (constantCoeff_rename ..).trans (R.model.hX₀ j)
  have coeffMap : ((H.map δ).subst Z).map ι =
      (H.map (R.chartField.val.toRingHom.comp (algebraMap (𝓞 R.chartField) R.chartField))).subst
        (fun j ↦ rename reindex ((R.model.X j).map ι)) := by
    rw [map_subst (hasSubst_of_constantCoeff_zero zero), MvPowerSeries.map_map]
    exact congrArg ((H.map (ι.comp δ)).subst) (funext fun j ↦ (rename_map ..).symm)
  let U := rename reindex (R.model.U.map ι)
  have nU : U ≠ 0 := by
    have cc : constantCoeff U ≠ 0 := by
      rw [show U = _ from rfl, constantCoeff_rename,constantCoeff_map]
      exact (map_ne_zero ι).mpr R.model.hU₀
    exact fun h ↦ cc (h ▸ map_zero _)
  have full := (JointStageRealization.physicalVacuum_integralExpansion P s).2.2
  have physical := signedCoefficient_reads R.model.K R.le_modelK
  have equal : (f _ y).map ι = ((H.map δ).subst Z).map ι :=
    mul_left_cancel₀ nU (physical.trans (full.symm.trans (congrArg (U * ·) coeffMap.symm)))
  apply MvPowerSeries.ext
  intro n
  apply ι.injective
  simpa only [coeff_map] using congrArg (coeff n) equal

/-- On the coefficient extension used by the joint realization, the algebraic
section still has the original integral expansion, now evaluated in the
parameters of that extended model on its own primitive formal point. -/
theorem _root_.ERH.JointStageRealization.extendField_signedSectionCoefficient (P : Parameters k) (s : ℕ)
    (T : IntermediateField ℚ ℂ) [NumberField T]
    (j : (JointStageRealization.exists_physical P s).choose.model.K ≤ T) :
    let R := (JointStageRealization.exists_physical P s).choose
    let S := R.extendField T j
    let G := S.modelStage
    let i := canonicalCMStageOver_originIdx P s S.model.K S.le_modelK
    let y := (canonicalCMStageOver_primitiveFormalPoint P s S.model.K S.le_modelK).choose
    let δ := (IntermediateField.inclusion (R.chartField_le_modelK.trans (show R.model.K ≤ S.model.K from j))).toRingHom.comp
      (algebraMap (𝓞 R.chartField) R.chartField)
    G.principal.section i _ y = (R.integralVacuumSectionSeries.map δ).subst
      (fun l ↦ rename (fun b : P.Φ s ↦ (b, ())) (S.model.X l)) := by
  intro R S G i y δ
  let incl : R.model.K ≤ S.model.K := j
  let ι := (IntermediateField.inclusion incl).toRingHom
  let reindex := fun b : P.Φ s ↦ (b, ())
  let Z := fun l ↦ rename reindex (R.model.X l)
  have zero (l : P.Φ s) : constantCoeff (Z l) = 0 :=
    (constantCoeff_rename ..).trans (R.model.hX₀ l)
  have transport := canonicalCMStageOver_signedCoefficient_baseChange P s R.le_modelK incl
  refine transport.symm.trans ((congrArg (MvPowerSeries.map ι)
    (JointStageRealization.modelStage_signedSectionCoefficient P s)).trans ?_)
  rw [map_subst (hasSubst_of_constantCoeff_zero zero), MvPowerSeries.map_map]
  exact congrArg ((R.integralVacuumSectionSeries.map δ).subst) (funext fun l ↦ (rename_map ..).symm)

open New.Space New.ModelDescent in
/-- On every finite standard power, the coefficient-field witness of the selected
model's frame is the product of its unit times the signed algebraic section on
its own primitive formal point, pulled back along the coordinate projections. -/
theorem _root_.ERH.JointStageRealization.modelStage_frame_eq_signedProduct (P : Parameters k) (s : ℕ)
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd] :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := R.modelStage
    let i := canonicalCMStageOver_originIdx P s R.model.K R.le_modelK
    let y := (canonicalCMStageOver_primitiveFormalPoint P s R.model.K R.le_modelK).choose
    let unit := rename (fun l : P.Φ s ↦ (l, ())) R.model.U
    (R.model.frame.1 V).choose = ∏ b : n,
      rename (fun l : P.Φ s × Unit ↦ (l.1,b)) (unit * G.principal.section i _ y) := by
  intro R G i y unit
  let ι := R.model.K.val.toRingHom
  let f := G.principal.section i _ y
  let V₁ := stdSpace (P.E s) Unit
  let δ := (IntermediateField.inclusion R.chartField_le_modelK).toRingHom.comp
    (algebraMap (𝓞 R.chartField) R.chartField)
  let Z := fun j ↦ rename (fun l : P.Φ s ↦ (l, ())) (R.model.X j)
  have coeff : f = (R.integralVacuumSectionSeries.map δ).subst Z :=
    JointStageRealization.modelStage_signedSectionCoefficient P s
  have zero (j : P.Φ s) : constantCoeff (Z j) = 0 := (constantCoeff_rename ..).trans (R.model.hX₀ j)
  have axes := (JointStageRealization.exists_physical P s).choose_spec.axes
  have single : (unit * f).map ι = R.model.a • V₁.jetSeriesPi R.model.s_upper V₁.vacElem := by
    rw [map_mul, coeff, map_subst (hasSubst_of_constantCoeff_zero zero), MvPowerSeries.map_map]
    simp only [unit, Z, ← rename_map]
    rw [axes,R.model_a_eq_vacuumScale]
    exact (JointStageRealization.physicalVacuum_integralExpansion P s).2.2
  have read := (R.model.frame.1 V).choose_spec
  have product : (∏ b : n, rename (fun l : P.Φ s × Unit ↦ (l.1,b)) (unit * f)).map ι =
      (R.model.a ^ Fintype.card n) • V.jetSeriesPi R.model.s_upper V.vacElem := by
    rw [Parameters.jetSeriesPi_vacElem_eq_prod V R.model.s_upper, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_smul, map_prod]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [← rename_map, single, smul_eq_C_mul, smul_eq_C_mul, map_mul, rename_C]
  apply MvPowerSeries.ext
  intro d
  apply ι.injective
  simpa only [coeff_map] using congrArg (MvPowerSeries.coeff d) (read.trans product.symm)

open New.Space New.MarkedFrame in
/-- On a further coefficient field the physical frame reads the same normalized
section, on one chart of the integral model for all finite standard powers. -/
theorem _root_.ERH.JointStageRealization.frame_signedProduct_over
    (P : Parameters k) (s : ℕ) (K : IntermediateField ℚ ℂ) [NumberField K]
    (l : (JointStageRealization.exists_physical P s).choose.model.K ≤ K) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := canonicalCMStageOver P s K (R.le_modelK.trans l)
    let y := (canonicalCMStageOver_primitiveFormalPoint P s K (R.le_modelK.trans l)).choose
    let incl := (IntermediateField.inclusion l).toRingHom
    let unit := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map incl)
    ∃ i : G.principal.chart, LandsIn y (G.principal.line.opens i) ∧
      ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd],
        (R.model.frame.1 V).choose.map incl = ∏ b : n,
          rename (fun j : P.Φ s × Unit ↦ (j.1,b)) (unit * G.principal.section i _ y) := by
  intro R G y incl unit
  let A := R.modelStage
  let yA := (canonicalCMStageOver_primitiveFormalPoint P s R.model.K R.le_modelK).choose
  let a := canonicalCMStageOver_originIdx P s R.model.K R.le_modelK
  let π := (canonicalCMStageOver_signedPullback_between P s R.le_modelK l).choose.left
  have origin := canonicalCMStageOver_originIdx_landsIn P s R.model.K R.le_modelK
  have hit : LandsIn yA (A.principal.line.opens a) := landsIn_of_constantCoeff
    ((canonicalCMStageOver_primitiveFormalPoint P s R.model.K R.le_modelK).choose_spec.2.1.symm ▸ origin.comp _)
  obtain ⟨e, opens, value⟩ : ∃ e : G.principal.chart ≃ A.principal.chart,
      (∀ b, G.principal.line.opens b = π ⁻¹ᵁ A.principal.line.opens (e b)) ∧
      ∀ b, LandsIn (0 : Over.mk (𝟙 _) ⟶ A.principal.group).left (A.principal.line.opens (e b)) →
        G.principal.section b _ y = (A.principal.section (e b) _ yA).map incl :=
    canonicalCMStageOver_formalSection_pullback P s R.le_modelK l
  let i := e.symm a
  have index_eq : e i = a := e.apply_symm_apply a
  have open_eq := opens i
  rw [index_eq] at open_eq
  have val := value i
  rw [index_eq] at val
  refine ⟨i, ?_, ?_⟩
  · rw [open_eq]
    apply landsIn_preimage.mpr
    exact (canonicalCMStageOver_primitiveFormalPoint_projection P s R.le_modelK l).symm ▸ hit.comp _
  · intro n _ _ ε V _
    have frame := JointStageRealization.modelStage_frame_eq_signedProduct P s V
    change (R.model.frame.1 V).choose = ∏ b : n, rename (fun j : P.Φ s × Unit ↦ (j.1,b))
      (rename (fun j : P.Φ s ↦ (j, ())) R.model.U * A.principal.section a _ yA) at frame
    rw [frame, map_prod]
    apply Finset.prod_congr rfl
    intro b _
    rw [← rename_map, map_mul, ← rename_map, val origin]

open New.MarkedFrame in
/-- The unit chosen by the joint model reads the absolute frame of the original
canonical stage along every rescaled line, at its prescribed origin index. -/
theorem _root_.ERH.JointStageRealization.canonicalStage_frame_readsTaylor (P : Parameters k) (s : ℕ)
    (r : P.Φ s → ℂ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := canonicalCMStage P s
    let B := rename (fun l : P.Φ s ↦ (l, ())) (R.model.U.map R.model.K.val.toRingHom)
    ReadsTaylor (B.rescale (fun l ↦ r l.1))
      (fun z ↦ G.chart.basis (fun q ↦ (r q.1 * R.model.s_upper q.1) * z q) (canonicalCMStage_originIdx P s)) := by
  intro R G B v
  let i := canonicalCMStage_originIdx P s
  let w (j : P.Φ s) := r j * v (j, ())
  let path (c : ℂ) (q : P.Φ s × Unit) := (r q.1 * R.model.s_upper q.1) * (c * v q)
  have hit : LandsIn (G.chart.point 0) (G.principal.line.opens i) := by
    rw [SignedCharts.point_zero]
    exact (canonicalCMStage_originIdx_landsIn P s).comp _
  have read := R.U_reads w
  rw [show R.originChartIdx = _ from (JointStageRealization.exists_physical P s).choose_spec.originIdx] at read
  have base := read.trans (canonicalCMStageOver_originIdx_absoluteTaylor P s R.chartField
    R.le_chartField R.model.s_upper w)
  have arc (c : ℂ) : (fun q : P.Φ s × Unit ↦ R.model.s_upper q.1 * (c * w q.1)) = path c := by
    funext ⟨q,⟨⟩⟩
    dsimp [w,path]
    ring
  refine ⟨(G.chart.analytic 0 i hit).comp_of_eq (show AnalyticAt ℂ path 0 from
    AnalyticAt.pi fun q ↦ analyticAt_const.mul (analyticAt_id.mul analyticAt_const))
    (funext fun q ↦ by simp), ?_⟩
  change alongLine v (B.rescale _) = _
  rw [alongLine_rescale]
  have reindex : alongLine ((fun q : P.Φ s × Unit ↦ r q.1) * v) B =
      alongLine w (R.model.U.map R.model.K.val.toRingHom) := by
    rw [alongLine_eq_subst, Cubical.subst_rename _
      (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries _), alongLine_eq_subst]
    rfl
  exact reindex.trans (base.trans (congrArg taylorAtZero (funext fun c ↦ congrArg (fun z ↦ G.chart.basis z i) (arc c))))

open New.MarkedFrame New.ModelDescent New.Space in
/-- On an integral disk the distinguished chart contains the whole disk.
The signed algebraic section evaluated over the valuation ring is the
regular factor of the rescaled vacuum jet in the actual model frame. -/
theorem _root_.ERH.JointStageRealization.canonicalStage_signedSection_on_disk
    (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (r : P.Φ s → ℂ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := canonicalCMStage P s
    let i := canonicalCMStage_originIdx P s
    let ρ := fun q : P.Φ s × Unit ↦ r q.1
    let x := fun (z : P.Φ s × Unit → ℂ) q ↦ (r q.1 * R.model.s_upper q.1) * z q
    let B := rename (fun l : P.Φ s ↦ (l, ())) (R.model.U.map R.model.K.val.toRingHom)
    ∀ D : IntegralMarkedDisk p (fun z ↦ (G.chart.integralChartPoint (p := p) (x z)).left),
      let y := (G.chart.originDisk x D).point
      LandsIn y (G.principal.line.opens i) ∧
        B.rescale ρ * (G.principal.section i _ y).map embValRing.subtype =
          R.model.a • (stdSpace (P.E s) Unit).jetSeriesPi (r * R.model.s_upper) (stdSpace (P.E s) Unit).vacElem := by
  intro R G i ρ x B D y
  have h0 : x 0 = 0 := funext fun q ↦ mul_zero _
  have inside : LandsIn y (G.principal.line.opens i) := by
    apply ERH.GeometricSuppliers.landsIn_formalPoint_of_constantSection
    rw [show specMap constantCoeff ≫ y = _ from G.chart.originDisk_constantCoeff_eq_origin x h0 D]
    exact (canonicalCMStage_originIdx_landsIn P s).comp _
  have hit : LandsIn (G.chart.point 0) (G.principal.line.opens i) := by
    rw [SignedCharts.point_zero]
    exact (canonicalCMStage_originIdx_landsIn P s).comp _
  let t := r * R.model.s_upper
  let pt := originTaylorPoint G.chart t
  have atPoint := isTaylorPoint_originTaylorPoint G.chart t
  have read := JointStageRealization.canonicalStage_frame_readsTaylor P s r
  have frame : B.rescale ρ = originFrameSeries G.chart t hit := by
    apply eq_of_forall_alongLine
    intro v
    let scale (q : P.Φ s × Unit) := t q.1
    have analytic : AnalyticAt ℂ (fun z ↦ G.chart.basis (scale * z) i) 0 :=
      (G.chart.analytic 0 i hit).comp_of_eq ((analyticAt_const (v := scale)).mul analyticAt_id) (mul_zero scale)
    exact (read v).2.trans ((exists_lineTaylor analytic).choose_spec v).symm
  have regular := G.principal.isSection.1 i
  have coefficient : (G.principal.section i _ y).map embValRing.subtype =
      G.principal.section i _ pt := by
    apply eq_of_forall_alongLine
    intro v
    have first := ((G.chart.originDisk x D).reads (G.principal.section i) regular inside v).2
    have second := (atPoint (U := G.principal.line.opens i) (by simpa only [mul_zero] using hit)).2
      (G.principal.section i) regular v
    exact first.trans second.symm
  refine ⟨inside, ?_⟩
  rw [frame, coefficient]
  exact G.chart.originFrame_mul_section_jet t G.principal.isSection R.hvac hit

/-- At the auxiliary prime the prescribed Cartier radius is exactly the signed
exit radius. The equality includes the ramified half-weight rows. -/
theorem _root_.ERH.AuxPrimeMarked.norm_exitScale (P : Parameters k) (s : ℕ)
    [PadicPlace P.d] (τ : P.Φ s) :
    ‖(P.exists_splitWildExitScale s P.d τ).choose‖ =
      (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s)) := by
  have cop := (P.coprime_q₁_d s).symm
  have good : ¬ P.d ∣ P.q₁ s := fun h ↦ P.d_prime.ne_one
    (Nat.dvd_one.1 (cop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h))
  have gain : 1 / ((P.d : ℝ) - 1) - (AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s =
      (P.splitWildPartnerGain s P.d τ : ℝ) := by
    rw [AuxPrimeMarked.rate, P.splitWildPartnerGain_eq_tsum τ]
    apply tsum_congr
    intro e
    split_ifs with he
    · rw [P.frobPatternWeight_eq_frobPartnerWeight good P.d_not_dvd_discr he τ, div_eq_mul_inv, inv_pow]
    · rfl
  rw [(P.exists_splitWildExitScale s P.d τ).choose_spec]
  congr 1
  change -(1 / ((P.d : ℝ) - 1) - (P.splitWildPartnerGain s P.d τ : ℝ)) = _
  linarith

open New.Variety New.Space in
/-- The absolute frame reads the signed section on the whole physical origin disk at every finite place. -/
theorem _root_.ERH.JointStageRealization.physicalSignedExitDisk (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (r : P.Φ s → ℂ)
    (hr : ∀ j, ‖ιₚ (r j)‖ ≤ ‖(P.exists_splitWildExitScale s p j).choose‖) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := canonicalCMStage P s
    let i := canonicalCMStage_originIdx P s
    let x := fun (z : P.Φ s × Unit → ℂ) q ↦ (r q.1 * R.model.s_upper q.1) * z q
    let B := rename (fun l : P.Φ s ↦ (l, ())) (R.model.U.map R.model.K.val.toRingHom)
    ∃ D : IntegralMarkedDisk p (fun z ↦ (G.chart.integralChartPoint (p := p) (x z)).left),
      let y := (G.chart.originDisk x D).point
      LandsIn y (G.principal.line.opens i) ∧
        ReadsTaylor (B.rescale (fun q ↦ r q.1)) (fun z ↦ G.chart.basis (x z) i) ∧
        B.rescale (fun q ↦ r q.1) * (G.principal.section i _ y).map embValRing.subtype =
          R.model.a • (stdSpace (P.E s) Unit).jetSeriesPi (r * R.model.s_upper) (stdSpace (P.E s) Unit).vacElem := by
  intro R G i x B
  let M := physicalIntegralModel P s
  let a := (physicalPrimitiveCoordinates P s).scale
  have chart : M.stage.HasSignedExitChart p a := by
    apply M.stage.exists_signedExitDisk_of_integralLieVectors p a (physicalPrimitiveCoordinates P s).nonzero
      (fun ⟨τ,()⟩ ↦ physicalIntegralModel_localLieVectors P s p τ)
    exact (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback M.stage.principal.group.hom (integralBase M.F.val.toRingHom p)) M.dimension
  obtain ⟨_,_,_,_,_,disks⟩ := IntegralCMStage.HasSignedExitChart.prescribedDisks M.stage chart
  obtain ⟨D,_⟩ := disks r hr
  have axes : R.model.s_upper = a := (JointStageRealization.exists_physical P s).choose_spec.axes
  let disk : IntegralMarkedDisk p (fun z ↦ (G.chart.integralChartPoint (p := p) (x z)).left) := by
    dsimp only [x]
    rw [axes]
    exact D
  obtain ⟨inside,sectionEq⟩ := JointStageRealization.canonicalStage_signedSection_on_disk P s p r disk
  exact ⟨disk,inside,JointStageRealization.canonicalStage_frame_readsTaylor P s r,sectionEq⟩

open New.Variety New.MarkedFrame in
/-- The unsquared integral cube of the normalized physical frame holds on the closed exit polydisk, including at two. -/
theorem _root_.ERH.JointStageRealization.physicalExitFrameCube (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (r : P.Φ s → ℂ)
    (hr : ∀ j, ‖ιₚ (r j)‖ ≤ ‖(P.exists_splitWildExitScale s p j).choose‖) :
    let R := (JointStageRealization.exists_physical P s).choose
    WildThetaDisc.HasIntegralCube ((R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)).rescale (fun j ↦ ιₚ (r j))) := by
  intro R
  let G := canonicalCMStage P s
  let i := canonicalCMStage_originIdx P s
  let B := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom)
  obtain ⟨D,inside,read,_⟩ := JointStageRealization.physicalSignedExitDisk P s p r hr
  have cube := G.chart.hasIntegralCube_basis_of_originDisk (G.integralCubeLaw P s) R.model.s_upper r B D inside read
  have value := congrArg PowerSeries.constantCoeff ((JointStageRealization.physicalFrame_reading P s).2 0)
  change PowerSeries.constantCoeff (alongLine 0 (R.model.U.map R.model.K.val.toRingHom)) = _ at value
  rw [constantCoeff_alongLine,constantCoeff_taylorAtZero] at value
  have one : constantCoeff B = 1 := by
    rw [show B = _ from rfl,constantCoeff_rename,value]
    simpa only [Pi.zero_apply,mul_zero,Pi.zero_def] using (JointStageRealization.physicalFrame_reading P s).1
  dsimp only at cube
  rw [one,inv_one,one_smul] at cube
  change WildThetaDisc.HasIntegralCube (((rename Prod.fst (rename (fun j : P.Φ s ↦ (j, ()))
    (R.model.U.map R.model.K.val.toRingHom))).map ιₚ).rescale _) at cube
  rw [rename_rename] at cube
  change WildThetaDisc.HasIntegralCube (((rename id (R.model.U.map R.model.K.val.toRingHom)).map ιₚ).rescale _) at cube
  simpa only [rename_id_apply,MvPowerSeries.map_map] using cube

private theorem integralCube_rescale_of_norm_le_one {I : Type} [Finite I]
    {p : ℕ} [Fact p.Prime] {F : MvPowerSeries I ℂ_[p]} (cube : WildThetaDisc.HasIntegralCube F)
    (a : I → ℂ_[p]) (ha : ∀ i, ‖a i‖ ≤ 1) : WildThetaDisc.HasIntegralCube (F.rescale a) := by
  classical
  obtain ⟨U, integral, equation⟩ := cube
  let b (q : Fin 3 × I) := a q.2
  have face (S : Finset (Fin 3)) :
      WildThetaDisc.cubeValue (F.rescale a) S = (WildThetaDisc.cubeValue F S).rescale b := by
    let Z (j : I) : MvPowerSeries (Fin 3 × I) ℂ_[p] := ∑ i ∈ S, MvPowerSeries.X (i,j)
    have hZ : HasSubst Z := hasSubst_of_constantCoeff_zero (fun j ↦ by simp [Z])
    change (F.rescale a).subst Z = (F.subst Z).rescale b
    rw [Tate.RescaleSubst.rescale_subst b hZ,Tate.RescaleSubst.subst_rescale a hZ]
    apply congrArg F.subst
    funext j
    have scaleX (q : Fin 3 × I) : rescale b (MvPowerSeries.X q : MvPowerSeries _ ℂ_[p]) = b q • MvPowerSeries.X q := by
      rw [rescale_eq_subst, subst_X (HasSubst.smul_X b)]
      rfl
    simp only [Z, Finset.smul_sum, map_sum, scaleX]
    rfl
  refine ⟨U.rescale b, fun d ↦ ?_, ?_⟩
  · simp only [coeff_rescale, norm_mul, Finsupp.prod, norm_prod, norm_pow]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (integral d)
    exact Finset.prod_le_one₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
      (fun j _ ↦ pow_le_one₀ (norm_nonneg _) (ha j.2))
  · unfold WildThetaDisc.CubeEquation at equation ⊢
    simpa only [face, map_mul] using congrArg (rescale b) equation

/-- At every prime, the unsquared cube holds for arbitrary local scales in the
closed exit disk, including when some axes are collapsed. -/
theorem _root_.ERH.JointStageRealization.physicalExitFrameCube_at_localScales
    (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ_[p])
    (ht : ∀ i, ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖) :
    let R := (JointStageRealization.exists_physical P s).choose
    WildThetaDisc.HasIntegralCube ((R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)).rescale t) := by
  intro R
  obtain ⟨r,hr⟩ := P.exists_complex_splitWildExitScale s p 0
  let a (i : P.Φ s) := ιₚ (r i)
  have radius (i : P.Φ s) : ‖a i‖ = ‖(P.exists_splitWildExitScale s p i).choose‖ := by
    simpa only [a,Pi.zero_apply,Rat.cast_zero,sub_zero,(P.exists_splitWildExitScale s p i).choose_spec] using (hr i).2
  have nz (i : P.Φ s) : a i ≠ 0 := (map_ne_zero ιₚ).mpr (hr i).1
  have shrink (i : P.Φ s) : ‖t i / a i‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr (nz i)),radius]
    exact ht i
  have cube := JointStageRealization.physicalExitFrameCube P s p r (fun i ↦ (radius i).le)
  have small := integralCube_rescale_of_norm_le_one cube (fun i ↦ t i / a i) shrink
  rw [rescale_rescale] at small
  have cancel : (fun j ↦ ιₚ (r j)) * (fun i ↦ t i / a i) = t := by
    funext i
    change a i * (t i / a i) = t i
    field_simp [nz i]
  simpa only [cancel] using small

open New.Space in
/-- Clearing a prime-to-p torsion translate gives a single prefactor in the
normalized frame, integral at all scales up to the signed exit radii. -/
theorem _root_.ERH.JointStageRealization.physicalTorsionFactor_on_all_exitScales
    (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s) (m : ℕ)
    (hm : p.Coprime m) (hγ : m • γ ∈ idealLattice (P.E s) Unit) :
    let R := (JointStageRealization.exists_physical P s).choose
    let B := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    let W := stdSpace (P.E s) Unit
    ∃ H : MvPowerSeries (P.Φ s × Unit) ℂ_[p],
      (W.jetSeriesPi (fun j ↦ m * R.model.s_upper j)
        (W.ϱ (finVec (finiteImage γ)) (R.model.a • W.vacElem))).map ιₚ = B ^ (m ^ 2) * H ∧
      ∀ t : P.Φ s → ℂ_[p], (∀ j, ‖t j‖ ≤ ‖(P.exists_splitWildExitScale s p j).choose‖) →
        H.rescale (fun q ↦ t q.1) ∈ seriesToCp.range := by
  intro R B W
  let G := canonicalCMStage P s
  let F := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom)
  obtain ⟨r,hr⟩ := P.exists_complex_splitWildExitScale s p 0
  have rad (j : P.Φ s) : ‖ιₚ (r j)‖ = ‖(P.exists_splitWildExitScale s p j).choose‖ := by
    simpa only [Pi.zero_apply,Rat.cast_zero,sub_zero,(P.exists_splitWildExitScale s p j).choose_spec] using (hr j).2
  obtain ⟨D,inside,read,_⟩ := JointStageRealization.physicalSignedExitDisk P s p r (fun j ↦ (rad j).le)
  have primitive : ∃ γ, ‖ιₚ (ratShift γ (G.chart.sectionFunction G.principal.section) 0)‖ = 1 := by
    rw [R.hvac]
    exact R.exists_unit_ratShift p
  have factors := G.chart.clearedTorsionFactors R.model R.model.s_upper r (fun j ↦ (hr j).1)
    G.principal.section G.principal.isSection primitive F D inside read
  have same : F.map ιₚ = B := by rw [show F = _ from rfl, ← rename_map, MvPowerSeries.map_map]
  obtain ⟨H, integral, factor⟩ := factors γ m hm hγ
  refine ⟨H, ?_, fun t ht ↦ New.Raynaud.mem_range_seriesToCp_iff.mpr (fun d ↦ ?_)⟩
  · change (rescale (1 : P.Φ s × Unit → ℂ_[p]) _) = _ at factor
    simpa only [same, rescale_one, RingHom.id_apply] using factor
  · have top := (New.Raynaud.mem_range_seriesToCp_iff.mp integral) d
    simp only [coeff_rescale, norm_mul, Finsupp.prod, norm_prod, norm_pow] at top ⊢
    refine le_trans (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ ?_ ?_) (norm_nonneg _)) top
    · exact fun _ _ ↦ pow_nonneg (norm_nonneg _) _
    · exact fun q _ ↦ pow_le_pow_left₀ (norm_nonneg _) ((ht q.1).trans_eq (rad q.1).symm) _

/-- On the selected model all the cleared prime-to-p torsion factors are
integral for the prescribed tuple of local scales. -/
theorem _root_.ERH.JointStageRealization.physicalTorsionFactors_on_exitDisk (P : Parameters k)
    (s p : ℕ) [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ_[p])
    (ht : ∀ j, ‖t j‖ ≤ ‖(P.exists_splitWildExitScale s p j).choose‖) :
    let R := (JointStageRealization.exists_physical P s).choose
    let B := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    HasClearedTorsionFactors R.model R.model.s_upper 1 t B := by
  intro R B γ m hm hγ
  obtain ⟨H, factor, integral⟩ := JointStageRealization.physicalTorsionFactor_on_all_exitScales P s p γ m hm hγ
  refine ⟨H, integral t ht, ?_⟩
  change rescale (1 : P.Φ s × Unit → ℂ_[p]) _ = _
  simpa only [rescale_one, RingHom.id_apply] using factor

open New.Space in
/-- All matrix ranks use the normalized physical frame on every local exit
polydisk, with no loss in the scale of the cleared jets. -/
theorem _root_.ERH.JointStageRealization.physicalExitTranslatedFrame (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ_[p])
    (ht : ∀ j, ‖t j‖ ≤ ‖(P.exists_splitWildExitScale s p j).choose‖)
    {n' n : Type} [Fintype n'] [DecidableEq n'] [Fintype n] [DecidableEq n] {ε : n' × n → ℤˣ}
    (V : Space (P.E s) (n' × n) ε) [V.IsStd] :
    let R := (JointStageRealization.exists_physical P s).choose
    let B := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    ∃ T : TranslatedCommonFrame p B t (primeToTorsionJets (p := p) V R.model R.model.s_upper), T.s_scale = 1 := by
  intro R B
  exact ⟨TranslatedCommonFrame.of_primeToTorsionJets R.model R.model.s_upper 1 t (fun _ ↦ norm_one)
    B (JointStageRealization.physicalTorsionFactors_on_exitDisk P s p t ht) V,rfl⟩

open New.Variety New.Space in
/-- Every prescribed auxiliary radius has an integral disk on the original
physical canonical stage. Its signed section and the model unit give the
entire vacuum jet in the prescribed frame on that disk. -/
theorem _root_.ERH.JointStageRealization.physicalAuxiliarySignedDisk (P : Parameters k) (s : ℕ)
    [PadicPlace P.d] (r : P.Φ s → ℂ)
    (hr : ∀ τ, ‖ιₚ (r τ)‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s))) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := canonicalCMStage P s
    let i := canonicalCMStage_originIdx P s
    let x := fun (z : P.Φ s × Unit → ℂ) q ↦ (r q.1 * R.model.s_upper q.1) * z q
    let B := rename (fun l : P.Φ s ↦ (l, ())) (R.model.U.map R.model.K.val.toRingHom)
    ∃ D : IntegralMarkedDisk P.d (fun z ↦ (G.chart.integralChartPoint (p := P.d) (x z)).left),
      let y := (G.chart.originDisk x D).point
      LandsIn y (G.principal.line.opens i) ∧
        ReadsTaylor (B.rescale (fun q ↦ r q.1)) (fun z ↦ G.chart.basis (x z) i) ∧
        B.rescale (fun q ↦ r q.1) * (G.principal.section i _ y).map embValRing.subtype =
          R.model.a • (stdSpace (P.E s) Unit).jetSeriesPi (r * R.model.s_upper) (stdSpace (P.E s) Unit).vacElem := by
  exact JointStageRealization.physicalSignedExitDisk P s P.d r
    (fun j ↦ ((hr j).trans (AuxPrimeMarked.norm_exitScale P s j).symm).le)

open New.Variety New.MarkedFrame in
/-- At the prescribed auxiliary radii the actual normalized unit of the
physical realization satisfies the integral cube relation. -/
theorem _root_.ERH.JointStageRealization.physicalAuxiliaryFrameCube (P : Parameters k) (s : ℕ)
    [PadicPlace P.d] (r : P.Φ s → ℂ)
    (hr : ∀ τ, ‖ιₚ (r τ)‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s))) :
    let R := (JointStageRealization.exists_physical P s).choose
    WildThetaDisc.HasIntegralCube ((R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)).rescale (fun j ↦ ιₚ (r j))) := by
  exact JointStageRealization.physicalExitFrameCube P s P.d r
    (fun j ↦ ((hr j).trans (AuxPrimeMarked.norm_exitScale P s j).symm).le)

/-- Every chosen tuple of auxiliary Cartier roots lifts exactly through the
given complex embedding, including all ramified and unramified marks. -/
theorem _root_.ERH.AuxPrimeMarked.exists_complex_lifts (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (t : P.Φ s → valRingCp P.d)
    (ht : ∀ j, (t j : ℂ_[P.d]) ^ AuxPrimeMarked.denom P s = (P.d : ℂ_[P.d]) ^ AuxPrimeMarked.numer P s j) :
    ∃ r : P.Φ s → ℂ, ∀ j, ιₚ (r j) = (t j : ℂ_[P.d]) ∧
      ‖ιₚ (r j)‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s j : ℝ) / AuxPrimeMarked.denom P s)) := by
  obtain ⟨a,ha⟩ := AuxPrimeMarked.exists_scales P s
  have lift (j : P.Φ s) : ∃ z : ℂ, ιₚ z = (t j : ℂ_[P.d]) := by
    let f : Polynomial ℂ := Polynomial.X ^ AuxPrimeMarked.denom P s - Polynomial.C ((P.d : ℂ) ^ AuxPrimeMarked.numer P s j)
    apply exists_map_eq_of_splits ιₚ (p := f) (Polynomial.monic_X_pow_sub_C _ (AuxPrimeMarked.denom_pos P s).ne') (IsAlgClosed.splits _)
    simp [f,ht j]
  choose r read using lift
  refine ⟨r,fun j ↦ ⟨read j,?_⟩⟩
  rw [read j, ← (ha j).2]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (AuxPrimeMarked.denom_pos P s).ne').mp
  rw [← norm_pow, ← norm_pow, ht j, (ha j).1]

/-- The integral cube holds at the particular valuation-ring roots selected by
the marked Cartier construction, with neither a complex radius nor a disk input. -/
theorem _root_.ERH.JointStageRealization.physicalAuxiliaryCartierCube (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    let R := (JointStageRealization.exists_physical P s).choose
    let t := (AuxPrimeMarked.exists_scales P s).choose
    WildThetaDisc.HasIntegralCube ((R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)).rescale (fun j ↦ (t j : ℂ_[P.d]))) := by
  intro R t
  obtain ⟨r,lift⟩ := AuxPrimeMarked.exists_complex_lifts P s t (fun j ↦ ((AuxPrimeMarked.exists_scales P s).choose_spec j).1)
  have cube := JointStageRealization.physicalAuxiliaryFrameCube P s r (fun j ↦ (lift j).2)
  simpa only [show (fun j ↦ ιₚ (r j)) = (fun j ↦ (t j : ℂ_[P.d])) from funext fun j ↦ (lift j).1] using cube

/-- Clearing any prime-to-auxiliary torsion translate factors its vacuum jet
by the prescribed power of the model unit, integrally at the chosen Cartier roots. -/
theorem _root_.ERH.JointStageRealization.physicalAuxiliaryTorsionFactors (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (t : P.Φ s → valRingCp P.d)
    (ht : ∀ j, (t j : ℂ_[P.d]) ^ AuxPrimeMarked.denom P s = (P.d : ℂ_[P.d]) ^ AuxPrimeMarked.numer P s j) :
    let R := (JointStageRealization.exists_physical P s).choose
    let B := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    HasClearedTorsionFactors R.model R.model.s_upper 1 (fun j ↦ (t j : ℂ_[P.d])) B := by
  obtain ⟨r,lift⟩ := AuxPrimeMarked.exists_complex_lifts P s t ht
  apply JointStageRealization.physicalTorsionFactors_on_exitDisk P s P.d
  intro j
  rw [← (lift j).1, (lift j).2, AuxPrimeMarked.norm_exitScale]

open New.Space in
/-- All prime-to-auxiliary translated jets, in every finite standard matrix
rank, have one common frame at the selected marked roots and scale one. -/
theorem _root_.ERH.JointStageRealization.physicalAuxiliaryTranslatedFrame (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    {n' n : Type} [Fintype n'] [DecidableEq n'] [Fintype n] [DecidableEq n] {ε : n' × n → ℤˣ}
    (V : Space (P.E s) (n' × n) ε) [V.IsStd] :
    let R := (JointStageRealization.exists_physical P s).choose
    let t := (AuxPrimeMarked.exists_scales P s).choose
    let B := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    ∃ T : TranslatedCommonFrame P.d B (fun j ↦ (t j : ℂ_[P.d]))
      (primeToTorsionJets (p := P.d) V R.model R.model.s_upper), T.s_scale = 1 := by
  intro R t B
  have factors := JointStageRealization.physicalAuxiliaryTorsionFactors P s t
    (fun j ↦ ((AuxPrimeMarked.exists_scales P s).choose_spec j).1)
  exact ⟨TranslatedCommonFrame.of_primeToTorsionJets R.model R.model.s_upper 1 _ (fun _ ↦ norm_one)
    B factors V,rfl⟩

open scoped TensorProduct in
open New.GeneralLevelSurj New.Space New.Variety ERH.CMCartierParameters in
/-- One number field realizes every marked wild kernel of the chosen physical stage.
The evaluations at its integral sections give the product coordinates at every
place above the prescribed place, including ramified extensions. -/
theorem _root_.ERH.JointStageRealization.physicalWildKernelCoordinatesAt (P : Parameters k) (s : ℕ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let M := R.model.K
    let G := R.modelStage
    letI := G.action
    ∀ (w : FinPlace M) (p : ℕ) [Fact p.Prime], (p : 𝓞 M) ∈ w.asIdeal →
      SplitsCompletely (P.E s) p → ∃ pl : PadicPlace p, letI := pl
        placeOfEmb (ιₚ.comp M.val.toRingHom) = w ∧
        ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (hMT : M ≤ T), ∀ β : 𝓞 P.F,
          let J := starIdeal (levelWildIdeal P s (p := p) β)
          let U := Submodule.torsionBySet (𝓞 (P.E s))
            (Over.mk (specMap (ringOfIntegersIncl hMT)) ⟶ G.principal.group) J
          let L := Submodule.torsionBySet (𝓞 (P.E s)) (AdelicTorsion (P.E s) Unit) J
          ∃ (e : L ≃ₗ[𝓞 (P.E s)] U),
            ((∀ a, complexBase T.val.toRingHom ≫ (e a).val.left =
              (markedTorsionPoint (M := G.principal.model G.parallelogram) G.uniformisation G.lattice a.val).left) ∧
              Nat.card U = J.absNorm) ∧
            ∃ (Y : Over (Spec (.of (𝓞 M)))) (_ : IsAbelianScheme Y) (_ : ModuleObj (𝓞 (P.E s)) Y)
              (q : G.principal.group ⟶ Y) (r : Y ⟶ G.principal.group),
              G.IsIntegralIdealQuotient J q r ∧
              ((canonicalCMStage P s).toIntegralCMStage P s).HasSignedQuotientDescent
                (G.toIntegralCMStage P s) R.le_modelK J q r ∧
              ∃ (B : CommAlgCat (𝓞 M)) (j : specOver (𝓞 M) B ⟶ G.principal.group) (g : L → B →+* 𝓞 T),
                IsFiniteKernelRing q B j ∧
                (∀ a, (g a).comp (algebraMap (𝓞 M) B) = ringOfIntegersIncl hMT ∧
                  specMap (g a) ≫ j.left = (e a).val.left) ∧
                ∀ u : FinPlace T, u.asIdeal.comap (ringOfIntegersIncl hMT) = w.asIdeal →
                  let W := u.adicCompletionIntegers T
                  let ι := algebraMap (𝓞 T) W
                  letI := (ι.comp (ringOfIntegersIncl hMT)).toAlgebra
                  ∃ c : W ⊗[𝓞 M] B ≃ₐ[W] (L → W), ∀ a b, c (1 ⊗ₜ[𝓞 M] b) a = ι (g a b) := by
  intro R M G
  let := G.action
  intro w p _ hw split
  obtain ⟨pl, place, T, nf, hMT, quotients⟩ :=
    canonicalCMStageOver_integralWildKernelPointsAt P s M R.le_modelK w p hw split
  let := pl
  refine ⟨pl, place, T, nf, hMT, fun β ↦ ?_⟩
  let I := levelWildIdeal P s (p := p) β
  have nz : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (placeOfEmb (ιₚ.comp (Φ τ))).ne_bot
  obtain ⟨Y, ab, act, q, r, full, signed, _, B, j, ker, _, points, coords⟩ := quotients β
  obtain ⟨reading, value, count⟩ :=
    MarkedPrincipalCMStage.IsIntegralIdealQuotient.fullIntegralIdealTorsion G (starIdeal_ne_bot nz) full points
  obtain ⟨labels, marked⟩ := G.adelicIdealTorsionEquiv (starIdeal I) (starIdeal_ne_bot nz)
  let L := Submodule.torsionBySet (𝓞 (P.E s)) (AdelicTorsion (P.E s) Unit) (starIdeal I)
  let X := Submodule.torsionBySet (𝓞 (P.E s))
    (Over.mk (complexBase M.val.toRingHom) ⟶ G.principal.group) (starIdeal I)
  let e := labels.trans reading.symm
  have restricted (a : L) : complexBase T.val.toRingHom ≫ (e a).val.left = (labels a).val.left :=
    (value (e a)).symm.trans (congrArg (fun z ↦ z.val.left) (reading.apply_symm_apply (labels a)))
  have kills {D : Over (Spec (.of (𝓞 M)))} (x : D ⟶ G.principal.group)
      (hx : x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ (starIdeal I)) : x ≫ q = 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rep, test, _⟩ := full
    exact (test x).mpr ((rep x).mpr hx)
  have sections (a : L) : ∃ g : B →+* 𝓞 T, g.comp (algebraMap (𝓞 M) B) = ringOfIntegersIncl hMT ∧
      specMap g ≫ j.left = (e a).val.left := by
    obtain ⟨t, ht⟩ := ker.exists_comp_eq (e a).val (kills _ (e a).property)
    obtain ⟨φ, hφ⟩ := Spec.map_surjective t.left
    refine ⟨φ.hom, ?_, (congrArg (· ≫ j.left) hφ).trans (congrArg CommaMorphism.left ht)⟩
    apply_fun (fun f ↦ specMap f) using fun _ _ eq ↦ congrArg CommRingCat.Hom.hom (Spec.map_injective eq)
    change specMap (φ.hom.comp (algebraMap (𝓞 M) B)) = specMap (ringOfIntegersIncl hMT)
    rw [← ModelDescent.spMap_comp_eq (f := algebraMap (𝓞 M) B) (g := φ.hom) rfl, show specMap φ.hom = _ from hφ]
    exact t.w
  choose g base integral using sections
  refine ⟨e, ⟨fun a ↦ (restricted a).trans (congrArg CommaMorphism.left (marked a)), count⟩,
    Y, ab, act, q, r, full, signed, B, j, g, ker, fun a ↦ ⟨base a, integral a⟩, fun u above ↦ ?_⟩
  let W := u.adicCompletionIntegers T
  let ι := algebraMap (𝓞 T) W
  let := (ι.comp (ringOfIntegersIncl hMT)).toAlgebra
  obtain ⟨c, eval⟩ := coords u above
  let reindex : (X → W) ≃ₐ[W] (L → W) :=
    { toFun := fun f a ↦ f (labels a)
      invFun := fun f x ↦ f (labels.symm x)
      left_inv := fun f ↦ funext fun x ↦ congrArg f (labels.apply_symm_apply x)
      right_inv := fun f ↦ funext fun a ↦ congrArg f (labels.symm_apply_apply a)
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  refine ⟨c.trans reindex, fun a b ↦ ?_⟩
  obtain ⟨h, hbase, hread, eqn⟩ := eval (labels a)
  have geom : complexBase T.val.toRingHom ≫ specMap (g a) ≫ j.left = (labels a).val.left :=
    (congrArg (complexBase T.val.toRingHom ≫ ·) (integral a)).trans (restricted a)
  have same : h = g a := (points (labels a).val (kills _ (labels a).property)).unique ⟨hbase, hread⟩ ⟨base a, geom⟩
  exact (eqn b).trans (congrArg (fun f : B →+* 𝓞 T ↦ ι (f b)) same)

open New.GeneralLevelSurj New.Space New.Variety ERH.CMCartierParameters in
/-- On the selected joint model, all the marked wild-ideal labels are integral
over one number field. Their restrictions to the complex fibre are exactly the
original marked points for every level element at the prescribed place. -/
theorem _root_.ERH.JointStageRealization.physicalIntegralWildLabelsAt (P : Parameters k) (s : ℕ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let M := R.model.K
    let G := R.modelStage
    letI := G.action
    ∀ (w : FinPlace M) (p : ℕ) [Fact p.Prime], (p : 𝓞 M) ∈ w.asIdeal →
      SplitsCompletely (P.E s) p → ∃ pl : PadicPlace p, letI := pl
        placeOfEmb (ιₚ.comp M.val.toRingHom) = w ∧
        ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (hMT : M ≤ T), ∀ β : 𝓞 P.F,
          let J := starIdeal (levelWildIdeal P s (p := p) β)
          let U := Submodule.torsionBySet (𝓞 (P.E s))
            (Over.mk (specMap (ringOfIntegersIncl hMT)) ⟶ G.principal.group) J
          ∃ e : Submodule.torsionBySet (𝓞 (P.E s)) (AdelicTorsion (P.E s) Unit) J ≃ₗ[𝓞 (P.E s)] U,
            (∀ a, complexBase T.val.toRingHom ≫ (e a).val.left =
              (markedTorsionPoint (M := G.principal.model G.parallelogram) G.uniformisation G.lattice a.val).left) ∧
            Nat.card U = J.absNorm := by
  intro R M G
  let := G.action
  intro w p _ hw split
  obtain ⟨pl, place, T, nf, hMT, coords⟩ := JointStageRealization.physicalWildKernelCoordinatesAt P s w p hw split
  let := pl
  refine ⟨pl, place, T, nf, hMT, fun β ↦ ?_⟩
  obtain ⟨e, marked, _⟩ := coords β
  exact ⟨e, marked⟩

/-- A generically nonzero section has unit value on every local chart of a
given integral point away from finitely many places of its number field. -/
private def localUnitOfGenericNonzero {T : IntermediateField ℚ ℂ} [NumberField T]
    {X : Scheme.{0}} {I : Type} (L : LineBundle X I) (v : I → PointFn X)
    (x : Spec (of (𝓞 T)) ⟶ X) (u : FinPlace T) : Prop :=
  let xC := complexBase T.val.toRingHom ≫ x
  let xu := localBase T u.asIdeal ≫ x
  (∃ i, LandsIn xC (L.opens i) ∧ v i _ xC ≠ 0) →
    ∀ j, LandsIn xu (L.opens j) → IsUnit (v j _ xu)

private theorem eventually_localUnitOfGenericNonzero {T : IntermediateField ℚ ℂ} [NumberField T]
    {X : Scheme.{0}} {I : Type} (L : LineBundle X I) {v : I → PointFn X} (hv : L.IsSection v)
    (x : Spec (of (𝓞 T)) ⟶ X) : ∀ᶠ u in Filter.cofinite, localUnitOfGenericNonzero L v x u := by
  let xC := complexBase T.val.toRingHom ≫ x
  by_cases live : ∃ i, LandsIn xC (L.opens i) ∧ v i _ xC ≠ 0
  · obtain ⟨i, hi, nz⟩ := live
    obtain ⟨r, hr⟩ := (hv.1 i).exists_ofSection
    let W := x ⁻¹ᵁ X.basicOpen r
    have nonempty : (W : Set (Spec (of (𝓞 T)))).Nonempty := by
      have hit : LandsIn xC (X.basicOpen r) :=
        (PointFn.landsIn_basicOpen hi r).mpr (by rwa [hr _ _ hi, isUnit_iff_ne_zero])
      exact ⟨_, landsIn_iff_mem.mp hit⟩
    let atPlace (u : FinPlace T) : PrimeSpectrum (𝓞 T) := ⟨u.asIdeal, u.isPrime⟩
    have inj : Function.Injective atPlace := fun _ _ h ↦
      IsDedekindDomain.HeightOneSpectrum.ext (congrArg PrimeSpectrum.asIdeal h)
    have good : ∀ᶠ u in Filter.cofinite, atPlace u ∈ W :=
      Filter.eventually_cofinite.mpr ((DedekindSpec.finite_compl_and_closed_of_isOpen_nonempty W nonempty).1.preimage inj.injOn)
    filter_upwards [good] with u hu
    intro _ j hj
    let xu := localBase T u.asIdeal ≫ x
    have loc : (localBase T u.asIdeal) (IsLocalRing.closedPoint (Localization.AtPrime u.asIdeal)) = atPlace u :=
      PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime u.asIdeal) u.asIdeal)
    have hit : LandsIn xu (X.basicOpen r) := by
      apply landsIn_iff_mem.mpr
      change (localBase T u.asIdeal) (IsLocalRing.closedPoint (Localization.AtPrime u.asIdeal)) ∈ W
      exact loc.symm ▸ hu
    have atI := hit.mono (X.basicOpen_le r)
    have unit := (PointFn.landsIn_basicOpen atI r).mp hit
    rw [hr _ _ atI] at unit
    exact isUnit_of_dvd_unit ⟨_, (hv.2 i j _ _ atI hj).trans (mul_comm ..)⟩ unit
  · exact Filter.Eventually.of_forall fun _ h ↦ (live h).elim

open New.GeneralLevelSurj New.Space New.Variety New.ModelDescent ERH.CMCartierParameters in
/-- At every finite place of a common torsion field the signed vacuum coefficient
at a marked wild-ideal label belongs to the local ring. The same coefficient
specializes over every algebra of that local ring and gives the analytic vacuum
for every rational representative of the label. A single finite set supports
the nonzero coefficient ideals for all level elements and all labels. -/
theorem _root_.ERH.JointStageRealization.physicalWildSectionReadingsAt (P : Parameters k) (s : ℕ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let M := R.model.K
    let G := R.modelStage
    letI := G.action
    ∀ (w : FinPlace M) (p : ℕ) [Fact p.Prime], (p : 𝓞 M) ∈ w.asIdeal →
      SplitsCompletely (P.E s) p → ∃ pl : PadicPlace p, letI := pl
        placeOfEmb (ιₚ.comp M.val.toRingHom) = w ∧
        ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (hMT : M ≤ T) (bad : Finset (FinPlace T)), ∀ β : 𝓞 P.F,
          let J := starIdeal (levelWildIdeal P s (p := p) β)
          let U := Submodule.torsionBySet (𝓞 (P.E s))
            (Over.mk (specMap (ringOfIntegersIncl hMT)) ⟶ G.principal.group) J
          let L := Submodule.torsionBySet (𝓞 (P.E s)) (AdelicTorsion (P.E s) Unit) J
          ∃ e : L ≃ₗ[𝓞 (P.E s)] U,
            (∀ a, complexBase T.val.toRingHom ≫ (e a).val.left =
              (markedTorsionPoint (M := G.principal.model G.parallelogram) G.uniformisation G.lattice a.val).left) ∧
            Nat.card U = J.absNorm ∧
            ∀ (a : L) (u : FinPlace T),
              let A := Localization.AtPrime u.asIdeal
              let x := localBase T u.asIdeal ≫ (e a).val.left
              ∃ (i : G.principal.chart) (b : A), LandsIn x (G.principal.line.opens i) ∧
                (u ∉ bad → b ≠ 0 → IsUnit b) ∧
                (∀ (D : CommRingCat) (f : A →+* D), G.principal.section i D (specMap f ≫ x) = f b) ∧
                (∀ (D : CommRingCat) (f : A →+* D) (j : G.principal.chart),
                  LandsIn (specMap f ≫ x) (G.principal.line.opens j) →
                    Ideal.span {G.principal.section j D (specMap f ≫ x)} = Ideal.span {f b}) ∧
                ∀ γ : Unit → P.E s, torsionClass (finiteImage γ) = a.val →
                  G.chart.basis (realImage γ) i ≠ 0 ∧
                  R.model.F_vac (realImage γ) =
                    G.chart.basis (realImage γ) i * T.val (localToField T u.asIdeal b) := by
  classical
  intro R M G
  let := G.action
  intro w p _ hw split
  obtain ⟨pl, place, T, nf, hMT, labels⟩ :=
    JointStageRealization.physicalIntegralWildLabelsAt P s w p hw split
  let := pl
  let D := Set.range (levelDefect P s (p := p))
  let J (d : D) := starIdeal (∏ τ ∈ d.val, (placeOfEmb (p := p) (ιₚ.comp (Φ τ))).asIdeal)
  let U (d : D) := Submodule.torsionBySet (𝓞 (P.E s))
    (Over.mk (specMap (ringOfIntegersIncl hMT)) ⟶ G.principal.group) (J d)
  have (d : D) : Finite (U d) := by
    obtain ⟨β, hd⟩ := d.property
    obtain ⟨_, _, count⟩ := labels β
    have eqJ : starIdeal (levelWildIdeal P s (p := p) β) = J d := by
      unfold J levelWildIdeal
      rw [hd]
    rw [eqJ] at count
    have nz : J d ≠ ⊥ := starIdeal_ne_bot
      (Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (placeOfEmb (p := p) (ιₚ.comp (Φ τ))).ne_bot)
    exact Nat.finite_of_card_ne_zero (count.trans_ne (mt Ideal.absNorm_eq_zero_iff.mp nz))
  have all : ∀ᶠ u in Filter.cofinite, ∀ (d : D) (t : U d),
      localUnitOfGenericNonzero G.principal.line G.principal.section t.val.left u :=
    Filter.eventually_all.mpr fun d ↦ Filter.eventually_all.mpr fun t ↦
      eventually_localUnitOfGenericNonzero _ G.principal.isSection t.val.left
  let fin := Filter.eventually_cofinite.mp all
  refine ⟨pl, place, T, nf, hMT, fin.toFinset, fun β ↦ ?_⟩
  obtain ⟨e, marked, count⟩ := labels β
  refine ⟨e, marked, count, fun a u ↦ ?_⟩
  let x := localBase T u.asIdeal ≫ (e a).val.left
  obtain ⟨i, inside⟩ := G.principal.line.exists_landsIn x
  let b := G.principal.section i _ x
  have eval (D : CommRingCat) (f : Localization.AtPrime u.asIdeal →+* D) :
      G.principal.section i D (specMap f ≫ x) = f b :=
    G.principal.isSection.1 i (ofHom f) x inside
  let σ := T.val.toRingHom.comp (localToField T u.asIdeal)
  have base : specMap σ ≫ localBase T u.asIdeal = complexBase T.val.toRingHom :=
    spMap_comp_eq (RingHom.ext fun t ↦ congrArg T.val (localToField_algebraMap u.asIdeal t))
  have generic : specMap σ ≫ x = complexBase T.val.toRingHom ≫ (e a).val.left :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (e a).val.left) base)
  refine ⟨i, b, inside, ?_, eval, ?_, fun γ hγ ↦ ?_⟩
  · intro hu nb
    have good := of_not_not fun hn ↦ hu (fin.mem_toFinset.mpr hn)
    let d : D := ⟨levelDefect P s (p := p) β, Set.mem_range_self _⟩
    apply good d (e a) ?_ i inside
    refine ⟨i, generic ▸ inside.comp _, ?_⟩
    rw [← generic, eval]
    exact (map_ne_zero T.val.toRingHom).mpr (fun h ↦ nb (localToField_injective u.asIdeal (h.trans (map_zero _).symm)))
  · intro D f j hj
    rw [← eval D f]
    have hi := inside.comp (specMap f)
    have overlap := G.principal.isSection.2
    exact le_antisymm
      (Ideal.span_singleton_le_span_singleton.mpr ⟨_, (overlap j i _ _ hj hi).trans (mul_comm ..)⟩)
      (Ideal.span_singleton_le_span_singleton.mpr ⟨_, (overlap i j _ _ hi hj).trans (mul_comm ..)⟩)
  have pt : specMap σ ≫ x = G.chart.point (realImage γ) := by
    rw [show x = _ from rfl, ← Category.assoc, base, marked a, ← hγ]
    exact congrArg Over.Hom.left
      (markedTorsionPoint_apply (M := G.principal.model G.parallelogram) G.uniformisation G.lattice γ)
  have inChart : LandsIn (G.chart.point (realImage γ)) (G.principal.line.opens i) := pt ▸ inside.comp _
  have coef := eval (of ℂ) σ
  rw [pt] at coef
  refine ⟨G.chart.nonzero _ _ inChart, ?_⟩
  exact (congrFun R.hvac_modelStage (realImage γ)).symm.trans
    ((G.chart.sectionFunction_eq G.principal.isSection inChart).trans (congrArg (G.chart.basis (realImage γ) i * ·) coef))

/-- Glue a finite collection of nonzero local principal ideals by taking the
corresponding powers of the primes in the ring of integers. -/
private theorem exists_ideal_of_local_coefficients {T : Type} [Field T] [NumberField T]
    (bad : Finset (FinPlace T)) (b : (u : FinPlace T) → Localization.AtPrime u.asIdeal)
    (nz : ∀ u, b u ≠ 0) (unit : ∀ u ∉ bad, IsUnit (b u)) :
    ∃ C : Ideal (𝓞 T), ∀ u : FinPlace T,
      C.map (algebraMap (𝓞 T) (Localization.AtPrime u.asIdeal)) = Ideal.span {b u} := by
  classical
  have power (u : FinPlace T) : ∃ n : ℕ, Ideal.span {b u} =
      (IsLocalRing.maximalIdeal (Localization.AtPrime u.asIdeal)) ^ n := by
    let A := Localization.AtPrime u.asIdeal
    let : IsDiscreteValuationRing A :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 T) u.ne_bot A
    obtain ⟨π, irreducible⟩ := IsDiscreteValuationRing.exists_irreducible A
    obtain ⟨n, eqn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      (mt Ideal.span_singleton_eq_bot.mp (nz u)) irreducible
    exact ⟨n, by rwa [irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]⟩
  choose n hn using power
  refine ⟨∏ v ∈ bad, v.asIdeal ^ n v, fun u ↦ ?_⟩
  let A := Localization.AtPrime u.asIdeal
  let f := algebraMap (𝓞 T) A
  have away (v : FinPlace T) (ne : v ≠ u) : (v.asIdeal ^ n v).map f = 1 := by
    have off : ¬ v.asIdeal ≤ u.asIdeal := fun h ↦
      ne (IsDedekindDomain.HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isMaximal.ne_top h))
    rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_top_of_not_le A off, ← Ideal.one_eq_top, one_pow]
  change Ideal.mapHom f (∏ v ∈ bad, v.asIdeal ^ n v) = _
  rw [map_prod]
  change (∏ v ∈ bad, (v.asIdeal ^ n v).map f) = _
  by_cases mem : u ∈ bad
  · rw [Finset.prod_eq_single u (fun v _ ne ↦ away v ne) (fun h ↦ (h mem).elim)]
    rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal u.asIdeal A, hn u]
  · rw [Finset.prod_eq_one (fun v hv ↦ away v (fun eqn ↦ mem (eqn ▸ hv)))]
    exact Ideal.one_eq_top.trans (Ideal.span_singleton_eq_top.mpr (unit u mem)).symm

open New.GeneralLevelSurj New.Space New.Variety New.ModelDescent ERH.CMCartierParameters in
/-- Each marked label has a unique integral coefficient ideal. In every algebra
of each local ring it generates the ideal of the signed section in every chart.
For a nonvanishing label its prime support lies in one set common to all levels. -/
theorem _root_.ERH.JointStageRealization.physicalWildSectionContentAt (P : Parameters k) (s : ℕ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let M := R.model.K
    let G := R.modelStage
    letI := G.action
    ∀ (w : FinPlace M) (p : ℕ) [Fact p.Prime], (p : 𝓞 M) ∈ w.asIdeal →
      SplitsCompletely (P.E s) p → ∃ pl : PadicPlace p, letI := pl
        placeOfEmb (ιₚ.comp M.val.toRingHom) = w ∧
        ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (hMT : M ≤ T)
          (bad : Finset (FinPlace T)), ∀ β : 𝓞 P.F,
          let J := starIdeal (levelWildIdeal P s (p := p) β)
          let U := Submodule.torsionBySet (𝓞 (P.E s))
            (Over.mk (specMap (ringOfIntegersIncl hMT)) ⟶ G.principal.group) J
          let L := Submodule.torsionBySet (𝓞 (P.E s)) (AdelicTorsion (P.E s) Unit) J
          ∃ e : L ≃ₗ[𝓞 (P.E s)] U,
            (∀ a, complexBase T.val.toRingHom ≫ (e a).val.left =
              (markedTorsionPoint (M := G.principal.model G.parallelogram) G.uniformisation G.lattice a.val).left) ∧
            Nat.card U = J.absNorm ∧ ∀ a : L, ∃! C : Ideal (𝓞 T),
            (∀ (u : FinPlace T) (D : CommRingCat) (f : Localization.AtPrime u.asIdeal →+* D)
                (j : G.principal.chart),
              let x := specMap f ≫ localBase T u.asIdeal ≫ (e a).val.left
              LandsIn x (G.principal.line.opens j) →
                C.map (f.comp (algebraMap (𝓞 T) (Localization.AtPrime u.asIdeal))) =
                  Ideal.span {G.principal.section j D x}) ∧
            (C ≠ ⊥ → ∀ u ∉ bad, C.map (algebraMap (𝓞 T) (Localization.AtPrime u.asIdeal)) = ⊤) ∧
            ∀ γ : Unit → P.E s, torsionClass (finiteImage γ) = a.val →
              (C = ⊥ ↔ R.model.F_vac (realImage γ) = 0) := by
  classical
  intro R M G
  let := G.action
  intro w p _ hw split
  obtain ⟨pl, place, T, nf, hMT, bad, readings⟩ :=
    JointStageRealization.physicalWildSectionReadingsAt P s w p hw split
  let := pl
  refine ⟨pl, place, T, nf, hMT, bad, fun β ↦ ?_⟩
  obtain ⟨e, marked, count, values⟩ := readings β
  refine ⟨e, marked, count, fun a ↦ ?_⟩
  choose i b inside unit eval compat analytic using values a
  have zeros (u : FinPlace T) (γ : Unit → P.E s) (hγ : torsionClass (finiteImage γ) = a.val) :
      b u = 0 ↔ R.model.F_vac (realImage γ) = 0 := by
    obtain ⟨nonzero, eqn⟩ := analytic u γ hγ
    rw [eqn, mul_eq_zero, or_iff_right nonzero]
    let σ := T.val.toRingHom.comp (localToField T u.asIdeal)
    exact ⟨fun h ↦ h ▸ map_zero σ, fun h ↦
      (T.val.injective.comp (localToField_injective u.asIdeal)) (h.trans (map_zero σ).symm)⟩
  obtain ⟨γ, hγ⟩ := exists_markedLabel a.val
  have global : ∃ C : Ideal (𝓞 T), ∀ u : FinPlace T,
      C.map (algebraMap (𝓞 T) (Localization.AtPrime u.asIdeal)) = Ideal.span {b u} := by
    by_cases dead : R.model.F_vac (realImage γ) = 0
    · exact ⟨⊥, fun u ↦ by rw [Ideal.map_bot, (zeros u γ hγ).mpr dead, Ideal.span_singleton_zero]⟩
    · have nz u := mt (zeros u γ hγ).mp dead
      exact exists_ideal_of_local_coefficients bad b nz fun u hu ↦ unit u hu (nz u)
  obtain ⟨C, loc⟩ := global
  have bot (u : FinPlace T) : C = ⊥ ↔ b u = 0 := by
    rw [← Ideal.span_singleton_eq_bot, ← loc]
    exact ⟨fun h ↦ h ▸ Ideal.map_bot, fun h ↦
      (Ideal.map_eq_bot_iff_of_injective
        (IsLocalization.injective (Localization.AtPrime u.asIdeal) u.asIdeal.primeCompl_le_nonZeroDivisors)).mp h⟩
  refine ⟨C, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u D f j x lands
    rw [← Ideal.map_map, loc, Ideal.map_span, Set.image_singleton]
    exact (compat u D f j lands).symm
  · intro live u hu
    rw [loc, Ideal.span_singleton_eq_top]
    exact unit u hu (mt (bot u).mpr live)
  · intro δ hδ
    let u := placeOfEmb (p := p) (ιₚ.comp T.val.toRingHom)
    exact (bot u).trans (zeros u δ hδ)
  · intro C' hC'
    apply Ideal.eq_of_localization_maximal fun Q hQ ↦ ?_
    let u : FinPlace T := ⟨Q, hQ.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField T)⟩
    let f := RingHom.id (Localization.AtPrime u.asIdeal)
    have one := hC'.1 u (of (Localization.AtPrime u.asIdeal)) f (i u) ((inside u).comp (specMap f))
    have two := compat u (of (Localization.AtPrime u.asIdeal)) f (i u) ((inside u).comp (specMap f))
    exact (one.trans two).trans (loc u).symm

open New.Space in
/-- The selected normalized realization has the exact split-level jet lattice for
every number of copies, on its own series over its own coefficient field. -/
theorem _root_.ERH.JointStageRealization.physicalLevelJetSpan (P : Parameters k) (s copies : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hcop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (D : ℕ) (hD : 3 * D + 2 ≤ min p₀ p₁) (c_v : ℂ_[p]) (hc_v : ‖c_v‖ = 1) :
    let R := (JointStageRealization.exists_physical P s).choose
    let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    let c_ratio : ℂ_[p] := c_v / ιₚ D_β
    let f_pow : MvPowerSeries (P.Φ s × Fin copies × Unit) ℂ_[p] :=
      ∏ b : Fin copies, rename (fun τ ↦ (τ, b, ()))
        ((R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)) ^ (p₀ * p₁))
    let X_copies : P.Φ s × Fin copies × Unit → MvPowerSeries (P.Φ s × Fin copies × Unit) ℂ_[p] :=
      fun y ↦ rename (fun τ' ↦ (τ', y.2.1, ()))
        ((R.model.X y.1).map (ιₚ.comp R.model.K.val.toRingHom))
    Submodule.span (valRingCp p)
      (Set.range fun y₀ : Matrix (Fin copies) Unit 𝔪.ResidueRing ↦
        JetModuleCriterion.jetTrunc D
          (((R.model.a ^ copies • ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin copies))).jetSeriesPi
              (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * R.model.s_upper τ)
              (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin copies))
                𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) =
    Submodule.map
      ((LinearMap.lsmul ℂ_[p] (JetModuleCriterion.JetSpace (P.Φ s × Fin copies × Unit) D ℂ_[p])
        (c_ratio ^ copies)).restrictScalars (valRingCp p))
      (JetModuleCriterion.jetFrameLattice (R := valRingCp p) D f_pow (T := X_copies)
        (fun y ↦ by
          change constantCoeff (rename (fun τ' ↦ (τ', y.2.1, ()))
            ((R.model.X y.1).map (ιₚ.comp R.model.K.val.toRingHom))) = 0
          rw [constantCoeff_rename, constantCoeff_map, R.model.hX₀, map_zero])) := by
  intro R δ ratio f_pow X_copies
  have axes := (JointStageRealization.exists_physical P s).choose_spec.1
  have scalar := (JointStageRealization.exists_physical P s).choose_spec.2
  have small : D < p := by
    obtain ⟨left,right⟩ := le_min_iff.mp hD
    rcases hp_lvl with rfl | rfl <;> omega
  have split : SplitsCompletely (P.E s) p := hp_lvl.elim (fun e ↦ e ▸ hspl₀) (fun e ↦ e ▸ hspl₁)
  apply ERH.SplitUnitAt.span_jetTrunc_modDatum_eq_of_oneCopy 𝔪 copies (p₀ * p₁) D small
    R.model.a (fun j ↦ Φ j (algebraMap P.F (P.E s) (β : P.F)) * R.model.s_upper j)
    ratio R.model.hX₀ (R.split_unit split)
  · intro W y b hb
    change R.model.s_upper = _ at axes
    change R.model.a = _ at scalar
    rw [axes,scalar]
    exact physicalIntegralModel_oneCopy_level_coefficients P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ hcop
      𝔪 h𝔪 D small c_v hc_v y ⟨b,hb⟩
  · change R.model.s_upper = _ at axes
    change R.model.a = _ at scalar
    rw [axes,scalar]
    exact physicalIntegralModel_oneCopy_level_lower P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ hcop
      𝔪 h𝔪 D hD c_v hc_v.le

/-- The normalized physical factory supplies the axis input of the existing
joint-stage conjugation caller at every stage. -/
theorem _root_.ERH.JointStageRealization.physical_hasPrimitiveAxes (P : Parameters k) (s : ℕ) :
    ConjugateAssembly.HasPrimitiveJointAxesAt (JointStageRealization.exists_physical P s).choose :=
  (JointStageRealization.exists_physical P s).choose.hasPrimitiveAxes_of_physicalScales
    (JointStageRealization.exists_physical P s).choose_spec.1

/-- The averaged height is sufficient for the one-sided conjugation datum
on the normalized family produced by the physical factory. -/
theorem _root_.ERH.ConjugateAssembly.eventually_hasOneSidedConjugateDatum_physical
    (P : Parameters k) (hAvg : YuanZhangAveraged P (bottomCMModelFamily P).height) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → HasOneSidedConjugateDatum P s
      (JointStageRealization.exists_physical P s).choose.model.s_upper :=
  ConjugateAssembly.eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes
    P (fun s ↦ (JointStageRealization.exists_physical P s).choose) hAvg 0
    (fun s _ ↦ JointStageRealization.physical_hasPrimitiveAxes P s)

/-- Existing split-section callers use the normalized physical realization. -/
theorem PhysicalSplitStageReadings.exists_jointRealization {P : Parameters k} {s : ℕ}
    (_r : PhysicalSplitStageReadings P s) :
    ∃ R : JointStageRealization P s, R.model.s_upper = (physicalPrimitiveCoordinates P s).scale ∧
      R.model.a = P.vacuumScale s :=
  let h := JointStageRealization.exists_physical P s
  ⟨h.choose, h.choose_spec.axes, h.choose_spec.scalar⟩

end

section

open CategoryTheory AlgebraicGeometry CommRingCat New.Variety New.MarkedFrame

/-- Adjoin a framed open to a line atlas. The old transition functions and the
coefficients of the specified frame are the transitions of the enlarged atlas. -/
private theorem exists_line_with_framed_open {X : Scheme} {I : Type}
    (L : LineBundle X I) (V : X.Opens) (a : I → PointFn X)
    (reg : ∀ i, (a i).IsRegularOn (V ⊓ L.opens i))
    (unit : ∀ i (B : CommRingCat) (t : Spec B ⟶ X), LandsIn t V → LandsIn t (L.opens i) → IsUnit (a i B t))
    (compat : ∀ i j (B : CommRingCat) (t : Spec B ⟶ X),
      LandsIn t V → LandsIn t (L.opens i) → LandsIn t (L.opens j) →
      a i B t = L.transition i j B t * a j B t) :
    ∃ N : LineBundle X (Option I), L.picClass = N.picClass ∧ N.opens none = V ∧
      (∀ i, N.opens (some i) = L.opens i) ∧
      (∀ i j, N.transition (some i) (some j) = L.transition i j) ∧
      ∀ i, N.transition (some i) none = a i := by
  let opens : Option I → X.Opens := fun i ↦ i.elim V L.opens
  let transition : Option I → Option I → PointFn X
    | none, none => 1
    | none, some j => fun B t ↦ Ring.inverse (a j B t)
    | some i, none => a i
    | some i, some j => L.transition i j
  let N : LineBundle X (Option I) := {
    opens := opens
    transition := transition
    cover := top_unique (L.cover ▸ iSup_le fun i ↦ le_iSup opens (some i))
    regular := by
      rintro (_ | i) (_ | j)
      · intro A B φ t _
        exact (map_one φ.hom).symm
      · intro A B φ t ht
        obtain ⟨hV,hj⟩ := landsIn_inf.mp ht
        change Ring.inverse (a j B (Spec.map φ ≫ t)) = φ (Ring.inverse (a j A t))
        rw [reg j φ t ht]
        have u := unit j A t hV hj
        apply (u.map φ.hom).mul_left_cancel
        rw [Ring.mul_inverse_cancel _ (u.map φ.hom), ← map_mul, Ring.mul_inverse_cancel _ u, map_one]
      · exact (reg i).mono (le_inf inf_le_right inf_le_left)
      · exact L.regular i j
    transition_self := by
      rintro (_ | i) B t h
      · rfl
      · exact L.transition_self i B t h
    transition_trans := by
      rintro (_ | i) (_ | j) (_ | l) B t hi hj hl
      · exact one_mul _
      · exact one_mul _
      · exact Ring.inverse_mul_cancel _ (unit j B t hi hj)
      · change Ring.inverse (a j B t) * L.transition j l B t = Ring.inverse (a l B t)
        apply (unit j B t hi hj).mul_left_cancel
        rw [← mul_assoc, Ring.mul_inverse_cancel _ (unit j B t hi hj), one_mul, compat j l B t hi hj hl,
          mul_assoc, Ring.mul_inverse_cancel _ (unit l B t hi hl), mul_one]
      · exact mul_one _
      · change a i B t * Ring.inverse (a l B t) = L.transition i l B t
        rw [compat i l B t hj hi hl, mul_assoc, Ring.mul_inverse_cancel _ (unit l B t hj hl), mul_one]
      · exact (compat i j B t hl hi hj).symm
      · exact L.transition_trans i j l B t hi hj hl }
  refine ⟨N,(LineBundle.picClass_eq_of_le (L := N) (M := L) some (fun _ ↦ le_rfl)
    (fun _ _ _ _ _ ↦ rfl)).symm,rfl,fun _ ↦ rfl,fun _ _ ↦ rfl,fun _ ↦ rfl⟩

/-- Restriction to the old charts identifies integral sections before and after
adjoining the framed open, with exact coordinates on every test algebra. -/
private theorem sections_of_extended_atlas {R : Type} [CommRing R] (A : Over (Spec (of R)))
    {I : Type} (L : LineBundle A.left I) (N : LineBundle A.left (Option I))
    (opens : ∀ i, N.opens (some i) = L.opens i)
    (trans : ∀ i j, N.transition (some i) (some j) = L.transition i j) :
    ∃ e : N.H0 R ≃ₗ[R] L.H0 R, ∀ q i, (e q).val i = q.val (some i) := by
  let res : N.H0 R →ₗ[R] L.H0 R := {
    toFun q := ⟨fun i ↦ q.val (some i), ⟨fun i ↦ opens i ▸ q.prop.1.1 (some i), by
      intro i j B t hi hj
      rw [← trans i j]
      exact q.prop.1.2 (some i) (some j) B t ((opens i).symm ▸ hi) ((opens j).symm ▸ hj)⟩,
      fun i B t h ↦ q.prop.2 (some i) B t (fun hi ↦ h (opens i ▸ hi))⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have inj : Function.Injective res := by
    intro q q' eqn
    apply H0_ext
    intro a r r' B t ht
    apply r.ext_of_dominant_of_isOpenCover (𝟙 A.left) r' L.isOpenCover _ B t ht
    intro i D x ha hi
    simp only [Category.comp_id] at ha ⊢
    have hi' := (opens i).symm ▸ hi
    rw [q.prop.1.2 a (some i) D x ha hi', q'.prop.1.2 a (some i) D x ha hi']
    exact congrArg (_ * ·) (congrArg (fun v : L.H0 R ↦ v.val i D x) eqn)
  let u (p : Option I × I) := N.transition p.1 (some p.2)
  have frame : (N.mul L.inv).IsFrame u := by
    refine ⟨⟨fun ⟨i,j⟩ ↦ ?_, ?_⟩, ?_⟩
    · change (N.transition i (some j)).IsRegularOn (N.opens i ⊓ L.opens j)
      rw [← opens]
      exact N.regular _ _
    · rintro ⟨i,j⟩ ⟨b,l⟩ D x hij hbl
      obtain ⟨hi,hj⟩ := landsIn_inf.mp hij
      obtain ⟨hb,hl⟩ := landsIn_inf.mp hbl
      change N.transition i (some j) D x =
        (N.transition i b D x * L.transition l j D x) * N.transition b (some l) D x
      rw [← trans l j, mul_right_comm, N.transition_trans i b (some l) D x hi hb ((opens l).symm ▸ hl),
        N.transition_trans i (some l) (some j) D x hi ((opens l).symm ▸ hl) ((opens j).symm ▸ hj)]
    · rintro ⟨i,j⟩ B x hx
      exact N.isUnit_transition (landsIn_inf.mp hx).1 ((opens j).symm ▸ (landsIn_inf.mp hx).2)
  obtain ⟨f,_,hf⟩ := exists_isPullbackVia (L := L) (𝟙 A) u
    (show (N.mul (L.pull (𝟙 A.left)).inv).IsFrame u from frame)
  have surj : Function.Surjective res := by
    intro s
    refine ⟨f s, H0_ext fun {i} _ _ B t hi ↦ ?_⟩
    have hn := (opens i).symm ▸ hi
    have read := hf s (some i) i B t hn (by simpa only [Over.id_left,Category.comp_id] using hi)
    change (f s).val (some i) B t = s.val i B t
    simpa only [u,N.transition_self _ _ _ hn,one_mul,Over.id_left,Category.comp_id] using read
  exact ⟨LinearEquiv.ofBijective res ⟨inj,surj⟩, fun _ _ ↦ rfl⟩

/-- The actual arithmetic frame gives an atlas of the original principal line
whose added affine chart contains the whole integral origin. In this presentation the
transition to that chart reads the selected arithmetic series on the formal point. -/
theorem physicalArithmeticFrame_originAtlas (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let L := G.principal.model G.parallelogram
    let σ := M.F.val.toRingHom
    let a := (physicalPrimitiveCoordinates P s).scale
    ∃ N : LineBundle L.X (Option L.chart), N.picClass = L.line.picClass ∧
      LandsIn L.origin (N.opens none) ∧ IsAffineOpen (N.opens none) ∧
      (∀ i, N.opens (some i) = L.line.opens i) ∧
      (∀ i j, N.transition (some i) (some j) = L.line.transition i j) ∧
      ∃ basis : Module.Basis Unit (𝓞 M.F) (N.H0 (𝓞 M.F)),
        (∀ i, (basis ()).val (some i) = G.principal.section i) ∧
        ∀ i (occ : LandsIn (G.chart.point 0) (L.line.opens i)),
        ((physicalArithmeticFrame P s).rename (fun j ↦ (j,()))).map σ =
          ERH.IntrinsicWeil.originFrameSeries G.chart a occ * N.transition (some i) none _ (ERH.IntrinsicWeil.originTaylorPoint G.chart a) := by
  intro M G L σ a
  obtain ⟨V,z,w,_,y,hz,frame,_,_,read,coeff⟩ := physicalArithmeticFrame_origin P s
  obtain ⟨_,_,_,regular⟩ := analyticBasis_on_framed_open G.chart V frame
  choose b reg val _ using regular
  have lift {B : CommRingCat} {t : Spec B ⟶ L.X} (h : LandsIn t V) :
      ∃ v : Spec B ⟶ V.toScheme, v ≫ V.ι = t := by
    refine ⟨_, IsOpenImmersion.lift_fac V.ι t ?_⟩
    rw [V.range_ι]
    rintro _ ⟨x,rfl⟩
    exact h (TopologicalSpace.Opens.mem_top x)
  have occ : LandsIn L.origin V := hz ▸ landsIn_comp_incl (t := z)
  obtain ⟨H,aff,sub,whole⟩ := physicalIntegralModel_affineOrigin P s V (by
    rintro _ ⟨x,rfl⟩
    exact occ (TopologicalSpace.Opens.mem_top x))
  obtain ⟨N,eqn,hV,opens,trans,add⟩ := exists_line_with_framed_open L.line H b
    (fun i ↦ (reg i).mono (inf_le_inf_right _ sub)) (by
    intro i B t ht hi
    obtain ⟨v,rfl⟩ := lift (ht.mono sub)
    exact (congrArg IsUnit (val i B v)).mpr (frame.2 i B v (landsIn_preimage.mpr hi))) (by
    intro i j B t ht hi hj
    obtain ⟨v,rfl⟩ := lift (ht.mono sub)
    exact (val i B v).trans ((frame.1.2 i j B v (landsIn_preimage.mpr hi)
      (landsIn_preimage.mpr hj)).trans (congrArg (_ * ·) (val j B v).symm)))
  obtain ⟨e, he⟩ := sections_of_extended_atlas G.principal.group L.line N opens trans
  have occH : LandsIn L.origin H := fun x _ ↦ whole ⟨x,rfl⟩
  refine ⟨N,eqn.symm,hV.symm ▸ occH,hV.symm ▸ aff,opens,trans,
    G.principal.basis.map e.symm,?_,?_⟩
  · intro i
    have h := he (e.symm (G.principal.basis ())) i
    exact h.symm.trans (congrArg (fun v : L.line.H0 (𝓞 M.F) ↦ v.val i) (e.apply_symm_apply _))
  intro i hi
  let v := specMap (MvPowerSeries.map σ) ≫ y
  have fac : v ≫ V.ι = ERH.IntrinsicWeil.originTaylorPoint G.chart a := (Category.assoc ..).trans read
  rw [add, ← fac]
  exact (coeff i hi).trans (congrArg (_ * ·) (val i _ v).symm)

/-- A frame on the old atlas extends to the enlarged atlas and agrees on all
old chart domains, including for points over nonreduced test algebras. -/
theorem frame_of_extended_atlas {X : Scheme} {I : Type}
    (L : LineBundle X I) (N : LineBundle X (Option I)) (opens : ∀ i, N.opens (some i) = L.opens i)
    (trans : ∀ i j, N.transition (some i) (some j) = L.transition i j)
    (r : I → PointFn X) (hr : L.IsFrame r) :
    ∃ v : Option I → PointFn X, N.IsFrame v ∧ ∀ i (B : CommRingCat) (t : Spec B ⟶ X),
      LandsIn t (L.opens i) → v (some i) B t = r i B t := by
  have iso : N.picClass = L.picClass := LineBundle.picClass_eq_of_le some
    (fun i ↦ (opens i).ge) (fun i j _ _ _ ↦ congrFun₂ (trans i j).symm _ _)
  obtain ⟨w,hw⟩ := (LineBundle.picClass_eq_iff.mp iso).exists_isFrame ⟨r, hr⟩
  have old : L.IsFrame (w ∘ some) := hw.comp_of_le some (fun i ↦ (opens i).ge)
    (fun i j _ _ _ _ ↦ congrFun₂ (trans i j).symm _ _)
  obtain ⟨c, hc⟩ := old.exists_eq_mul hr.1
  have top : ⊤ ≤ X.basicOpen c := le_of_cover L.isOpenCover fun i B t hi _ ↦ by
    apply (PointFn.landsIn_basicOpen landsIn_top c).mpr
    exact isUnit_of_mul_isUnit_left ((hc i B t hi) ▸ hr.2 i B t hi)
  refine ⟨fun i ↦ PointFn.ofSection c * w i, ⟨⟨fun i ↦ ?_,fun i j B t hi hj ↦ ?_⟩,fun i B t hi ↦ ?_⟩,?_⟩
  · exact ((PointFn.isRegularOn_ofSection c).mul (hw.1.1 i)).mono (le_inf le_top le_rfl)
  · change _ * w i B t = _ * (_ * w j B t)
    rw [hw.1.2 i j B t hi hj, mul_left_comm]
  · exact ((PointFn.landsIn_basicOpen landsIn_top c).mp ((landsIn_top (t := t)).mono top)).mul (hw.2 i B t hi)
  · exact fun i B t hi ↦ (hc i B t hi).symm

/-- A regular transition on the overlap reads the Taylor series in the
added frame by multiplying the old signed basis series by that transition. -/
private theorem frameTaylor_on_overlap {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)
    (a : P.Φ s → ℂ) (i : G.principal.chart)
    (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i))
    (V : G.principal.group.left.Opens) (hv : LandsIn (G.chart.point 0) V)
    (g : PointFn G.principal.group.left) (reg : g.IsRegularOn (G.principal.line.opens i ⊓ V))
    (H : (P.Φ s × Unit → ℂ) → ℂ)
    (overlap : ∀ z, LandsIn (G.chart.point z) (G.principal.line.opens i) →
      LandsIn (G.chart.point z) V → G.chart.basis z i * g _ (G.chart.point z) = H z)
    (v : P.Φ s × Unit → ℂ) :
    alongLine v (originFrameSeries G.chart a hi * g _ (originTaylorPoint G.chart a)) =
      taylorAtZero (fun c : ℂ ↦ H ((fun y ↦ a y.1) * (c • v))) := by
  let A : P.Φ s × Unit → ℂ := fun y ↦ a y.1
  let path (c : ℂ) := A * (c • v)
  have pzero : path 0 = 0 := by simp [path]
  have ha : AnalyticAt ℂ (fun w ↦ G.chart.basis (A * w) i) 0 :=
    (G.chart.analytic 0 i hi).comp_of_eq ((analyticAt_const (v := A)).mul analyticAt_id) (mul_zero A)
  have linear : AnalyticAt ℂ path 0 :=
    (analyticAt_const (v := A)).mul (analyticAt_id.smul (analyticAt_const (v := v)))
  have base := landsIn_inf.mpr ⟨hi,hv⟩
  have pt := isTaylorPoint_originTaylorPoint G.chart a
  have landing : LandsIn (G.chart.point ((fun y ↦ a y.1) * (0 : P.Φ s × Unit → ℂ)))
      (G.principal.line.opens i ⊓ V) := by rw [mul_zero]; exact base
  have read := (pt landing).2 _ reg v
  have basis : alongLine v (originFrameSeries G.chart a hi) =
      taylorAtZero (fun c ↦ G.chart.basis (path c) i) := (exists_lineTaylor ha).choose_spec v
  have hol := G.chart.holomorphic 0 reg base
  let b (c : ℂ) := G.chart.basis (path c) i
  let d (c : ℂ) := g _ (G.chart.point (path c))
  have hb : AnalyticAt ℂ b 0 := (G.chart.analytic 0 i hi).comp_of_eq linear pzero
  have hd : AnalyticAt ℂ d 0 := hol.2.comp_of_eq linear pzero
  refine (map_mul (alongLine v) _ _).trans ((congrArg₂ (· * ·) basis read).trans ?_)
  refine (taylorAtZero_mul hb hd).symm.trans (taylorAtZero_eq_of_germ ?_)
  have stay : Filter.Tendsto path (nhds 0) (nhds 0) := pzero ▸ linear.continuousAt
  filter_upwards [stay.eventually hol.1] with c hc
  exact overlap _ (landsIn_inf.mp hc).1 (landsIn_inf.mp hc).2

/-- Re-present the same integral CM group and generator on an extended atlas. The
signed analytic bases on the old charts and the full analytic section agree. -/
theorem PhysicalCMFibre.IntegralModel.extendOriginAtlas {P : Parameters k} {s : ℕ}
    {D₀ : PhysicalCMFibre P s} (M : D₀.IntegralModel)
    (N : LineBundle M.stage.principal.group.left (Option M.stage.principal.chart))
    (pic : N.picClass = M.stage.principal.line.picClass)
    (occ : LandsIn (0 : Over.mk (𝟙 _) ⟶ M.stage.principal.group).left (N.opens none))
    (aff : IsAffineOpen (N.opens none))
    (opens : ∀ i, N.opens (some i) = M.stage.principal.line.opens i)
    (trans : ∀ i j, N.transition (some i) (some j) = M.stage.principal.line.transition i j)
    (b : Module.Basis Unit (𝓞 M.F) (N.H0 (𝓞 M.F)))
    (gens : ∀ i, (b ()).val (some i) = M.stage.principal.section i)
    (a : P.Φ s → ℂ) (Q : MvPowerSeries (P.Φ s × Unit) ℂ)
    (series : ∀ i (h : LandsIn (M.stage.chart.point 0) (M.stage.principal.line.opens i)),
      Q = originFrameSeries M.stage.chart a h * N.transition (some i) none _ (originTaylorPoint M.stage.chart a)) :
    ∃ (T : IntegralCMStage P s M.F) (π : T.principal.group ≅ M.stage.principal.group)
      (j : T.principal.chart) (e : M.stage.principal.chart → T.principal.chart),
      (∃ B : D₀.IntegralModel, B.K = M.K ∧ B.F = M.F ∧ HEq B.group M.group ∧
        HEq B.marking M.marking ∧ HEq B.stage T) ∧
      T.principal.group = M.stage.principal.group ∧
      LandsIn (0 : Over.mk (𝟙 _) ⟶ T.principal.group).left (T.principal.line.opens j) ∧
      IsAffineOpen (T.principal.line.opens j) ∧
      (∀ z, T.chart.point z ≫ π.hom.left = M.stage.chart.point z) ∧
      (∀ i, T.principal.line.opens (e i) = π.hom.left ⁻¹ᵁ M.stage.principal.line.opens i) ∧
      (∀ i B x, T.principal.section (e i) B x = M.stage.principal.section i B (x ≫ π.hom.left)) ∧
      (∀ z i, LandsIn (M.stage.chart.point z) (M.stage.principal.line.opens i) → T.chart.basis z (e i) = M.stage.chart.basis z i) ∧
      T.chart.sectionFunction T.principal.section = M.stage.chart.sectionFunction M.stage.principal.section ∧
      ∀ v, alongLine v Q = taylorAtZero (fun c : ℂ ↦ T.chart.basis ((fun y ↦ a y.1) * (c • v)) j) := by
  let K := M.F
  let G := M.stage
  let D := G.principal
  let o := (0 : Over.mk (𝟙 _) ⟶ D.group).left
  obtain ⟨r,hr,oldrig⟩ := frame_of_extended_atlas (D.line.pull o) (N.pull o)
    (fun i ↦ congrArg (o ⁻¹ᵁ ·) (opens i))
    (fun i j ↦ congrArg (PointFn.pull o) (trans i j)) D.rigidification D.rigidified
  have symm : (N.pull (-𝟙 D.group).left).IsIsomorphic N := LineBundle.picClass_eq_iff.mp
    ((congrArg (Pic.pull (-𝟙 D.group).left) pic).trans ((LineBundle.picClass_eq_iff.mpr D.symmetric).trans pic.symm))
  let D' : PrincipalThetaModel K := {
    group := D.group, chart := Option D.chart, line := N, basis := b,
    rigidification := r, rigidified := hr, symmetric := symm }
  have par : D'.line.picClass.ParallelogramLaw := pic.symm ▸ G.parallelogram
  have div : HasSignedThetaDivisor (P := P) (n := s) (M := D'.model par)
      (markedExpMap G.uniformisation) D'.section := by
    intro z
    obtain ⟨i,hi,f,g,hf,hg,eqn⟩ := G.divisor z
    refine ⟨some i, (opens i).symm ▸ hi, f, g, hf, hg, ?_⟩
    change ∀ᶠ w in nhds z, _ = f w * ((b ()).val (some i)) _ _ ∧ ((b ()).val (some i)) _ _ = _
    rw [gens i]
    exact eqn
  let T : IntegralCMStage P s K := {
    principal := D', action := G.action, uniformisation := G.uniformisation, lattice := G.lattice,
    cm_marked := G.cm_marked, parallelogram := par, divisor := div, cube := pic.symm ▸ G.cube }
  let C := G.chart
  let A := T.chart
  let C' : SignedCharts K.val.toRingHom (D.model G.parallelogram) (P.E s) := {
    expMap := A.expMap, holomorphic := A.holomorphic, period := A.period
    basis z i := A.basis z (some i)
    nonzero z i hi := A.nonzero z (some i) ((opens i).symm ▸ hi)
    analytic z i hi := A.analytic z (some i) ((opens i).symm ▸ hi)
    transition z i j hi hj := by
      have h := A.transition z (some i) (some j) ((opens i).symm ▸ hi) ((opens j).symm ▸ hj)
      exact (congrArg (A.basis z (some i) * ·) (congrFun₂ (trans i j).symm _ _)).trans h
    automorphy l hl z i hi := A.automorphy l hl z (some i) ((opens i).symm ▸ hi)
    rigidified i hi := by
      have hi' : LandsIn (New.Arakelov.complexBase K.val.toRingHom) (o ⁻¹ᵁ N.opens (some i)) :=
        (congrArg (o ⁻¹ᵁ ·) (opens i)).symm ▸ hi
      exact (congrArg (A.basis 0 (some i) * ·) (oldrig i _ _ hi).symm).trans (A.rigidified (some i) hi') }
  have basis_eq (z) i (hi : LandsIn (C.point z) (D.line.opens i)) :
      A.basis z (some i) = C.basis z i := C'.basis_eq_of_expMap_eq C rfl z i hi
  have section_eq : A.sectionFunction T.principal.section = C.sectionFunction D.section := by
    funext z
    obtain ⟨i,hi⟩ := D.line.exists_landsIn (C.point z)
    have old := C.sectionFunction_eq D.isSection hi
    have new := A.sectionFunction_eq D'.isSection
      (show LandsIn (A.point z) (N.opens (some i)) from (opens i).symm ▸ hi)
    exact new.trans ((congrArg₂ (· * ·) (basis_eq z i hi) (congrFun₂ (gens i) _ _)).trans old.symm)
  let B : D₀.IntegralModel := {
    M with
    stage := T
    baseChange := M.baseChange
    half := fun γ hγ ↦ (congrArg (fun w ↦ ratShift γ w 0 ∈ K) section_eq).mpr (M.half γ hγ)
    dimension := M.dimension
    marking := M.marking
    marked := M.marked
    cmLinear := M.cmLinear
    signed := T.toMarkedPrincipalCMStage.line_on_cmVariety P s M.marking M.marked
    normalized := T.toMarkedPrincipalCMStage.existsUnique_normalizedSectionIso P s M.marking M.marked }
  refine ⟨T, Iso.refl _, none, some, ⟨B,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩, rfl, occ, aff, fun z ↦ Category.comp_id _, fun i ↦ ?_,
    fun i B x ↦ ?_, basis_eq, section_eq, ?_⟩
  · change N.opens (some i) = (𝟙 D.group.left) ⁻¹ᵁ D.line.opens i
    rw [Scheme.Hom.id_preimage]
    exact opens i
  · exact (congrFun₂ (gens i) B x).trans (congrArg (D.section i B) (Category.comp_id x).symm)
  · intro v
    obtain ⟨i,hi⟩ := D.line.exists_landsIn (G.chart.point 0)
    have origin : LandsIn (G.chart.point 0) (N.opens none) := by
      rw [SignedCharts.point_zero]
      exact occ.comp _
    have reg := N.regular (some i) none
    rw [opens i] at reg
    rw [series i hi]
    refine frameTaylor_on_overlap G a i hi (N.opens none) origin _ reg (fun z ↦ A.basis z none) ?_ v
    intro z ho hn
    exact (congrArg (· * _) (basis_eq z i ho).symm).trans
      (A.transition z (some i) none ((opens i).symm ▸ ho) hn)

/-- The signed arithmetic CM stage with its prescribed series read in one
affine integral-origin chart. Restriction to each original chart preserves the
integral generator, the marked exponential and its normalized analytic basis. -/
theorem physicalArithmeticFrame_markedOriginStage (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let a := (physicalPrimitiveCoordinates P s).scale
    ∃ (T : IntegralCMStage P s M.F) (π : T.principal.group ≅ G.principal.group)
      (j : T.principal.chart) (e : G.principal.chart → T.principal.chart),
      (∃ B : (physicalCMFibre P s).IntegralModel, B.K = M.K ∧ B.F = M.F ∧ HEq B.group M.group ∧
        HEq B.marking M.marking ∧ HEq B.stage T) ∧
      T.principal.group = G.principal.group ∧
      LandsIn (0 : Over.mk (𝟙 _) ⟶ T.principal.group).left (T.principal.line.opens j) ∧
      IsAffineOpen (T.principal.line.opens j) ∧
      (∀ z, T.chart.point z ≫ π.hom.left = G.chart.point z) ∧
      (∀ i, T.principal.line.opens (e i) = π.hom.left ⁻¹ᵁ G.principal.line.opens i) ∧
      (∀ i B x, T.principal.section (e i) B x = G.principal.section i B (x ≫ π.hom.left)) ∧
      (∀ z i, LandsIn (G.chart.point z) (G.principal.line.opens i) → T.chart.basis z (e i) = G.chart.basis z i) ∧
      T.chart.sectionFunction T.principal.section = G.chart.sectionFunction G.principal.section ∧
      T.chart.basis 0 j = 1 ∧
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((physicalArithmeticFrame P s).map M.F.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦ T.chart.basis (fun y ↦ a y.1 * (c * v y.1)) j / T.chart.basis 0 j) := by
  intro M G a
  let σ := M.F.val.toRingHom
  let Q := ((physicalArithmeticFrame P s).rename (fun i ↦ (i, ()))).map σ
  obtain ⟨N,pic,occ,aff,opens,trans,b,gens,series⟩ := physicalArithmeticFrame_originAtlas P s
  obtain ⟨T,π,j,e,model,grp,zero,affine,mark,covers,sections,bases,theta,read⟩ :=
    M.extendOriginAtlas N pic occ aff opens trans b gens a Q series
  have one : constantCoeff Q = 1 := by
    change constantCoeff (MvPowerSeries.map σ _) = 1
    rw [constantCoeff_map,constantCoeff_rename,(physicalArithmeticFrame_splitUnit P s).1,map_one]
  have initial := congrArg PowerSeries.constantCoeff (read 0)
  rw [constantCoeff_alongLine,one,constantCoeff_taylorAtZero] at initial
  have at0 : T.chart.basis 0 j = 1 := by simpa only [zero_smul,mul_zero] using initial.symm
  refine ⟨T,π,j,e,model,grp,zero,affine,mark,covers,sections,bases,theta,at0,?_⟩
  intro v
  have value := read (fun y ↦ v y.1)
  change alongLine (fun y : P.Φ s × Unit ↦ v y.1)
    (((physicalArithmeticFrame P s).rename (fun i ↦ (i, ()))).map σ) = _ at value
  rw [← rename_map, alongLine_eq_subst, Cubical.subst_rename _
    (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_linearSeries _))] at value
  rw [at0]
  refine ((alongLine_eq_subst v ((physicalArithmeticFrame P s).map σ)).trans value).trans ?_
  apply congrArg taylorAtZero
  funext c
  rw [div_one]
  apply congrArg (fun z ↦ T.chart.basis z j)
  funext y
  exact rfl

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat New.Arakelov New.Variety
  New.MarkedFrame New.ModelDescent New.PointFn ERH.ThetaModel
open scoped Classical MonoidalCategory

/-- The valuation-base exponential projects to the original signed marked
point, with the product-of-unit indexing of the principal uniformisation. -/
private theorem markedCartier_exp_projection (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K) (v : P.Φ s → ℂ) :
    let f := integralBase K.val.toRingHom p
    let π := (Over.mapPullbackAdj f).counit.app G.principal.group
    let U := principalCartierUniformisation G.principal G.uniformisation p
    atGeneric U.expMap v ≫ π.left = G.chart.point (fun j ↦ v j.1) := by
  intro f π U
  let c := complexBase K.val.toRingHom
  let q := (Over.mapPullbackAdj c).counit.app G.principal.group
  let H := isGroupBaseChange_counit (O := ℤ) (A := G.principal.group) f
  let Hc := isGroupBaseChange_counit (O := ℤ) (A := G.principal.group) c
  obtain ⟨i,_,proj⟩ := IsGroupBaseChange.exists_factorThrough H Hc
    ((Spec.map_comp _ _).symm : specMap embValRing.subtype ≫ f = c)
  rw [principalCartierUniformisation_generic G.principal G.uniformisation proj,Category.assoc,proj]
  exact (complexPointEquiv_left (M := G.principal.model G.parallelogram) Hc
    (G.uniformisation.expMap (fun j ↦ v j.1))).symm

/-- Regularity of a coordinate pulled back and centered along a section. -/
private theorem regular_centeredPull {X Y S : Scheme.{0}} (q : X ⟶ Y) (a : X ⟶ S) (o : S ⟶ X)
    {V : Y.Opens} (occ : LandsIn (o ≫ q) V) (t : Γ(Y,V)) :
    PointFn.IsRegularOn (fun B x ↦ ofSection t B (x ≫ q) - ofSection t B (x ≫ a ≫ o ≫ q))
      (q ⁻¹ᵁ V) := by
  intro B B' φ x hx
  have h := PointFn.isRegularOn_ofSection t
  have hz : LandsIn (x ≫ a ≫ o ≫ q) V := (occ.comp a).comp x
  rw [map_sub]
  exact congrArg₂ (fun u v : B' ↦ u - v)
    ((congrArg (ofSection t B') (Category.assoc _ x q)).trans (h φ _ (landsIn_preimage.mp hx)))
    ((congrArg (ofSection t B') (Category.assoc _ x (a ≫ o ≫ q))).trans (h φ _ hz))

/-- Pull the chosen global coordinate functions to the valuation fibre of the
joint model field. Subtract their values on the arithmetic zero section before
evaluation, so the resulting regular functions have the prescribed Taylor series. -/
theorem _root_.ERH.JointStageRealization.modelStage_coordinateReadings {P : Parameters k} {s : ℕ}
    (R : JointStageRealization P s) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let W := R.modelStage
    let A := (Over.pullback (integralBase R.model.K.val.toRingHom p)).obj W.principal.group
    let U := principalCartierUniformisation W.principal W.uniformisation p
    ∃ (V : A.left.Opens), LandsIn (integralZero (A := A) (Parameters.embValRingToValRingCp (p := p))) V ∧
      ∃ g : P.Φ s → PointFn A.left, (∀ i, (g i).IsRegularOn V) ∧
        ∀ i v, alongLine v ((R.model.X i).map R.model.K.val.toRingHom) =
          taylorAtZero (fun c : ℂ ↦ g i (of ℂ) (atGeneric U.expMap (R.model.s_upper * (c • v)))) := by
  intro W A U
  let G := R.chartStage
  let := G.action
  let := W.action
  let f := integralBase R.model.K.val.toRingHom p
  let b := specMap (ringOfIntegersIncl R.chartField_le_modelK)
  let q := (Over.mapPullbackAdj f).counit.app W.principal.group
  have projection : ∃ π : (Over.map b).obj W.principal.group ⟶ G.principal.group,
      IsGroupBaseChange (R := 𝓞 (P.E s)) b π ∧ ∀ w, W.chart.point w ≫ π.left = G.chart.point w := by
    obtain ⟨π,cart,_,mark,_⟩ := canonicalCMStageOver_signedPullback_between P s R.le_chartField R.chartField_le_modelK
    exact ⟨π,cart,mark⟩
  obtain ⟨π,cart,mark⟩ := projection
  let proj : A.left ⟶ G.principal.group.left := q.left ≫ π.left
  let o := (0 : 𝟙_ _ ⟶ A).left
  let z : A.left ⟶ G.principal.group.left := A.hom ≫ o ≫ proj
  let V := proj ⁻¹ᵁ R.originOpen
  have zeroW : o ≫ q.left = f ≫ zeroSection W.principal.group := by
    let H := isGroupBaseChange_counit (O := 𝓞 (P.E s)) f (A := W.principal.group)
    exact (congrArg Over.Hom.left (H.push_zero (u := 𝟙 _) (Category.id_comp f))).trans (comp_zeroSection _).symm
  have zeroG : zeroSection W.principal.group ≫ π.left = b ≫ zeroSection G.principal.group :=
    (congrArg Over.Hom.left (cart.push_zero (u := 𝟙 _) (Category.id_comp b))).trans (comp_zeroSection _).symm
  have inside : LandsIn (o ≫ proj) R.originOpen := by
    change LandsIn (o ≫ q.left ≫ π.left) R.originOpen
    erw [← Category.assoc, zeroW, Category.assoc, zeroG]
    exact (R.origin_landsIn.comp b).comp f
  have point (w : P.Φ s → ℂ) : atGeneric U.expMap w ≫ proj = G.chart.point (fun j ↦ w j.1) := by
    change atGeneric U.expMap w ≫ q.left ≫ π.left = _
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ π.left) (markedCartier_exp_projection P s p W w)).trans (mark _))
  have at0 (w : P.Φ s → ℂ) : atGeneric U.expMap w ≫ z = G.chart.point 0 := by
    have base : atGeneric U.expMap w ≫ A.hom = ValuativeArc.genericPt :=
      Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U.expMap w)
    change atGeneric U.expMap w ≫ A.hom ≫ o ≫ proj = _
    rw [← Category.assoc, base, ← Category.assoc]
    have zero := point 0
    rw [atGeneric_expMap_zero] at zero
    exact zero
  let g (i : P.Φ s) : PointFn A.left := fun B x ↦
    PointFn.ofSection (R.originCoords i) B (x ≫ proj) - PointFn.ofSection (R.originCoords i) B (x ≫ z)
  refine ⟨V, (landsIn_preimage.mpr inside).comp _, g, ?_, ?_⟩
  · exact fun i ↦ regular_centeredPull proj A.hom o inside (R.originCoords i)
  · intro i v
    refine (R.X_reads i v).trans (congrArg taylorAtZero ?_)
    funext c
    let w : P.Φ s → ℂ := fun l ↦ R.model.s_upper l * (c * v l)
    let h := PointFn.ofSection (R.originCoords i) (of ℂ)
    change h (G.chart.point (fun j ↦ w j.1)) - h (G.chart.point 0) =
      h (atGeneric U.expMap w ≫ proj) - h (atGeneric U.expMap w ≫ z)
    exact congrArg₂ (fun a b : ℂ ↦ a - b) (congrArg h (point w).symm) (congrArg h (at0 w).symm)

/-- All linear coefficients and the determinant test for the actual model-field
coordinates. The chosen chart over the smaller field is pulled to the same
marked stage on which the primitive integral jets are defined. -/
theorem _root_.ERH.JointStageRealization.physicalJacobian {P : Parameters k} {s : ℕ}
    (R : JointStageRealization P s) (axes : R.model.s_upper = (physicalPrimitiveCoordinates P s).scale)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    let J := Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (R.model.X i)
    (∀ i j, IsIntegral ℤ (J i j)) ∧ ‖ιₚ (R.model.K.val J.det)‖ = 1 := by
  intro J
  let G := R.chartStage
  let W := R.modelStage
  let := G.action
  let := W.action
  let b := specMap (ringOfIntegersIncl R.chartField_le_modelK)
  have projection : ∃ π : (Over.map b).obj W.principal.group ⟶ G.principal.group,
      IsGroupBaseChange (R := 𝓞 (P.E s)) b π ∧ ∀ w, W.chart.point w ≫ π.left = G.chart.point w := by
    obtain ⟨π,cart,_,mark,_⟩ := canonicalCMStageOver_signedPullback_between P s R.le_chartField R.chartField_le_modelK
    exact ⟨π,cart,mark⟩
  obtain ⟨π,cart,mark⟩ := projection
  let V := π.left ⁻¹ᵁ R.originOpen
  let z := pullChart π R.originCoords
  have zero : (0 : 𝟙_ _ ⟶ W.principal.group).left ≫ π.left = b ≫ zeroSection G.principal.group :=
    (congrArg Over.Hom.left (cart.push_zero (u := 𝟙 _) (Category.id_comp b))).trans (comp_zeroSection _).symm
  have hit : LandsIn (0 : 𝟙_ _ ⟶ W.principal.group).left V :=
    landsIn_preimage.mpr (zero.symm ▸ R.origin_landsIn.comp b)
  have et := R.originCoords_isEtale.baseChange cart
  have read (i : P.Φ s) (v : P.Φ s → ℂ) : alongLine v ((R.model.X i).map R.model.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦ ofSection (z i) (of ℂ)
        (W.chart.point (fun y ↦ (physicalPrimitiveCoordinates P s).scale y.1 * (c * v y.1))) -
        ofSection (z i) (of ℂ) (W.chart.point 0)) := by
    refine (R.X_reads i v).trans (congrArg taylorAtZero ?_)
    funext c
    have hz (w : P.Φ s × Unit → ℂ) : ofSection (z i) (of ℂ) (W.chart.point w) =
        ofSection (R.originCoords i) (of ℂ) (G.chart.point w) :=
      (ofSection_pull (A' := W.principal.group) (A := G.principal.group) (p := π)
        (R.originCoords i) (of ℂ) (W.chart.point w)).trans (congrArg (ofSection (R.originCoords i) (of ℂ)) (mark w))
    rw [axes]
    exact (congrArg₂ (· - ·) (hz _) (hz 0)).symm
  exact ⟨canonicalCMStageOver_integralLinearCoefficients P s R.model.K R.le_modelK V z hit
    R.model.X R.model.hX₀ read,
    canonicalCMStageOver_unramifiedLinearMatrix P s R.model.K R.le_modelK p hu V z hit et
      R.model.X R.model.hX₀ read⟩

private theorem unit_entry_of_padic_det {I : Type} [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact p.Prime] (J : Matrix I I (valRingCp p)) (h : IsUnit J.det) (j : I) :
    ∃ i, IsUnit (J i j) := by
  by_contra! none
  let f := IsLocalRing.residue (valRingCp p)
  have zero : (f.mapMatrix J).det = 0 := Matrix.det_eq_zero_of_column_eq_zero j
    (fun i ↦ (IsLocalRing.residue_eq_zero_iff _).mpr (none i))
  exact (h.map f).ne_zero ((f.map_det J).trans zero)

/-- Each column of the physical differential has a unit entry at an unramified
place. The entries are integral even when the chosen coordinate field is smaller
than the field of the resulting model. -/
theorem _root_.ERH.JointStageRealization.physicalJacobianColumns {P : Parameters k} {s : ℕ}
    (R : JointStageRealization P s) (axes : R.model.s_upper = (physicalPrimitiveCoordinates P s).scale)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    (∀ i j : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single j 1) (R.model.X i)))‖ ≤ 1) ∧
      ∀ j : P.Φ s, ∃ i : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single j 1) (R.model.X i)))‖ = 1 := by
  let σ := ιₚ.comp R.model.K.val.toRingHom
  let J := Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (R.model.X i)
  obtain ⟨int,det⟩ := R.physicalJacobian axes p hu
  let B : Matrix (P.Φ s) (P.Φ s) (valRingCp p) :=
    fun i j ↦ ⟨σ (J i j),norm_le_one_of_isIntegral σ (int i j)⟩
  have mapB : (valRingCp p).subtype.mapMatrix B = σ.mapMatrix J := rfl
  have val : (valRingCp p).subtype B.det = σ J.det :=
    ((valRingCp p).subtype.map_det B).trans ((congrArg Matrix.det mapB).trans (σ.map_det J).symm)
  have unit : IsUnit B.det := isUnit_integer_iff_norm_eq_one.mpr ((congrArg (‖·‖) val).trans det)
  refine ⟨fun i j ↦ norm_le_one_of_isIntegral σ (int i j), ?_⟩
  intro j
  obtain ⟨i,hi⟩ := unit_entry_of_padic_det p B unit j
  exact ⟨i, isUnit_integer_iff_norm_eq_one.mp hi⟩

/-- At every good prime the chosen physical axes are primitive on the endpoint’s
model field. The nonzero coordinate is obtained by reducing the unit Jacobian
modulo the maximal ideal. -/
theorem _root_.ERH.JointStageRealization.modelStage_physicalDivisibilityData {P : Parameters k} {s : ℕ}
    (R : JointStageRealization P s) (axes : R.model.s_upper = (physicalPrimitiveCoordinates P s).scale) :
    R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ P.q₁ s → p ≠ P.d →
        DivisibilityAssembly.HasGoodPrimeMarkedStageData (p := p) R.model R.modelStage R.modelStage.parallelogram
          (DivisibilityAssembly.hasMarkedThetaPowers_of_stage R.modelStage) := by
  have jets : R.modelStage.HasIntegralMarkedTangents (T := R.model) := by
    rintro ⟨i,⟨⟩⟩
    change ∃ x, IsIntegralTangent R.modelStage.principal.group x ∧
      IsJet R.modelStage.chart.point 0 (LinearMap.applyₗ (Pi.single (i, ()) (R.model.s_upper i)))
        (specMap (dualMap (R.model.K.val.toRingHom.comp (algebraMap (𝓞 R.model.K) R.model.K))) ≫ x.left)
    rw [axes]
    exact canonicalCMStageOver_primitiveIntegralJet P s R.model.K R.le_modelK i
  refine ⟨jets,?_⟩
  intro p _ _ hq hd
  let hu := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hq hd
  obtain ⟨V,occ,g,reg,read⟩ := R.modelStage_coordinateReadings p
  let J := Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (R.model.X i)
  obtain ⟨_,columns⟩ := R.physicalJacobianColumns axes p hu
  have prim : IsPrimitiveMarkedTangentAt R.modelStage R.model.s_upper p := by
    intro j
    obtain ⟨i,hi⟩ := columns j
    refine ⟨V,g i,occ,reg i,?_⟩
    have e := congrArg (PowerSeries.coeff 1) (read i (Pi.single j (1 : ℂ)))
    rw [coeff_one_alongLine _ _ (by rw [constantCoeff_map,R.model.hX₀,map_zero]),
      coeff_taylorAtZero,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one] at e
    have path (c : ℂ) : R.model.s_upper * (c • Pi.single j (1 : ℂ)) = c • Pi.single j (R.model.s_upper j) := by
      ext l
      by_cases h : l = j <;> simp [h, mul_comm]
    simp_rw [path] at e
    have d := e.symm.trans (by simp [J, Pi.single_apply, ite_mul, coeff_map] : _ = R.model.K.val (J i j))
    rw [d]
    exact hi
  obtain ⟨i,inside,frame⟩ := R.integralOriginFrame_over R.model.K R.le_modelK
  let G := R.modelStage
  let f := integralBase R.model.K.val.toRingHom p
  let A := (Over.pullback f).obj G.principal.group
  let q := (Over.mapPullbackAdj f).counit.app G.principal.group
  have zero : (0 : 𝟙_ _ ⟶ A).left ≫ q.left = f ≫ zeroSection G.principal.group := by
    let H := isGroupBaseChange_counit (O := ℤ) f (A := G.principal.group)
    exact (congrArg Over.Hom.left (H.push_zero (u := 𝟙 _) (Category.id_comp f))).trans (comp_zeroSection _).symm
  apply DivisibilityAssembly.HasGoodPrimeMarkedStageData.of_primitiveAxes (three_le_of_not_dvd_q₁ P hq)
    hu jets prim i _ _ (fun _ ↦ V) (fun _ ↦ occ) g reg read
  · change LandsIn ((specMap _ ≫ (0 : 𝟙_ _ ⟶ A).left) ≫ q.left) _
    rw [Category.assoc, zero]
    exact (inside.comp f).comp _
  · intro v
    have h := frame v
    have args (c : ℂ) : (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * (c * v y.1)) =
        fun y ↦ c * (R.model.s_upper y.1 * v y.1) := funext fun y ↦ mul_left_comm _ _ _
    simp_rw [args] at h
    exact h

/-- The marked exponential visits a separating family on the entire integral group. -/
private theorem markedChart_separating {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ}
    [NumberField K] (G : MarkedPrincipalCMStage P s K) : IsSeparatingFamily G.chart.point := by
  let σ := K.val.toRingHom
  have inj := σ.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have : IsSchemeTheoreticallyDominant (complexBase σ) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ inj
  have base : IsDenseFamily (fun _ : Spec (of ℂ) ↦ complexBase σ) := by
    convert (complexBase σ).denseRange
    exact congrArg _ (by subsingleton)
  have onto : Function.Surjective G.chart.expMap :=
    (complexPointEquiv (M := G.principal.model G.parallelogram)
      (isGroupBaseChange_counit (O := ℤ) (complexBase σ) (A := G.principal.group))).surjective.comp
        G.uniformisation.surjective
  let : AlgebraicGeometry.IsIntegral G.principal.group.left :=
    isIntegral_left_of_isAbelianScheme G.principal.group
  refine ⟨(inferInstance : AlgebraicGeometry.IsReduced G.principal.group.left),
    base.of_fibres G.principal.group.hom ?_⟩
  intro _ x hx
  obtain ⟨z,hz⟩ := onto (Over.homMk x hx)
  exact ⟨z,congrArg CommaMorphism.left hz⟩

/-- Signed projections between canonical integral models compose on the nose.
The marked exponential determines the morphism on the entire integral group. -/
theorem _root_.ERH.canonicalCMStageOver_signedProjection_comp (P : Parameters k) (s : ℕ)
    {F T K : IntermediateField ℚ ℂ} [NumberField F] [NumberField T] [NumberField K]
    (hF : canonicalCMStageField P s ≤ F) (j : F ≤ T) (l : T ≤ K) :
    (canonicalCMStageOver_signedPullback_between P s (hF.trans j) l).choose.left ≫
      (canonicalCMStageOver_signedPullback_between P s hF j).choose.left =
      (canonicalCMStageOver_signedPullback_between P s hF (j.trans l)).choose.left := by
  let G := canonicalCMStageOver P s F hF
  let M := canonicalCMStageOver P s T (hF.trans j)
  let W := canonicalCMStageOver P s K (hF.trans (j.trans l))
  let := (G.toIntegralCMStage P s).action
  let := (M.toIntegralCMStage P s).action
  let := (W.toIntegralCMStage P s).action
  let d := specMap (ringOfIntegersIncl (j.trans l))
  let h₁ := canonicalCMStageOver_signedPullback_between P s hF j
  let h₂ := canonicalCMStageOver_signedPullback_between P s (hF.trans j) l
  let h₃ := canonicalCMStageOver_signedPullback_between P s hF (j.trans l)
  have base : specMap (ringOfIntegersIncl l) ≫ specMap (ringOfIntegersIncl j) = d := by
    simp only [d,specMap,← Spec.map_comp]
    rfl
  have first : IsPullback h₁.choose.left M.principal.group.hom G.principal.group.hom
      (specMap (ringOfIntegersIncl j)) := h₁.choose_spec.1.1
  have second : IsPullback h₂.choose.left W.principal.group.hom M.principal.group.hom
      (specMap (ringOfIntegersIncl l)) := h₂.choose_spec.1.1
  have square := second.paste_horiz first
  let q : (Over.map d).obj W.principal.group ⟶ G.principal.group :=
    Over.homMk (h₂.choose.left ≫ h₁.choose.left)
      (square.w.trans (congrArg (W.principal.group.hom ≫ ·) base))
  have mark₁ (z) : M.chart.point z ≫ h₁.choose.left = G.chart.point z := h₁.choose_spec.2.2.1 z
  have mark₂ (z) : W.chart.point z ≫ h₂.choose.left = M.chart.point z := h₂.choose_spec.2.2.1 z
  have mark₃ (z) : W.chart.point z ≫ h₃.choose.left = G.chart.point z := h₃.choose_spec.2.2.1 z
  let e (z : P.Φ s × Unit → ℂ) := (Over.map d).map (W.chart.expMap z)
  have same : q = h₃.choose := by
    apply (markedChart_separating W).hom_ext (e := e)
    intro z
    apply Over.OverMorphism.ext
    change W.chart.point z ≫ h₂.choose.left ≫ h₁.choose.left = W.chart.point z ≫ h₃.choose.left
    exact (Category.assoc (W.chart.point z) h₂.choose.left h₁.choose.left).symm.trans
      ((congrArg (· ≫ h₁.choose.left) (mark₂ z)).trans ((mark₁ z).trans (mark₃ z).symm))
  exact congrArg Over.Hom.left same

/-- The projective coordinates chosen on the chart field pull back unchanged
along the signed projection to any larger coefficient field. In particular
the divisibility model uses the original index set and the same power. -/
theorem _root_.ERH.JointStageRealization.pull_chartProjectiveCoordinates {P : Parameters k} {s : ℕ}
    (R : JointStageRealization P s) {J : Type} {d : ℕ}
    (B : LineBundle R.chartStage.principal.group.left J) (emb : B.IsProjEmbedding R.chartStage.principal.group.hom)
    (cls : B.picClass = d • R.chartStage.principal.line.picClass)
    (K : IntermediateField ℚ ℂ) [NumberField K] (j : R.chartField ≤ K) :
    let G := canonicalCMStageOver P s K (R.le_chartField.trans j)
    let π := (canonicalCMStageOver_signedPullback_between P s R.le_chartField j).choose
    (B.pull π.left).IsProjEmbedding G.principal.group.hom ∧
      (B.pull π.left).picClass = d • G.principal.line.picClass := by
  intro G π
  let A := (canonicalCMStageOver P s R.chartField R.le_chartField).toIntegralCMStage P s
  let W := (canonicalCMStageOver P s K (R.le_chartField.trans j)).toIntegralCMStage P s
  let : ModuleObj (𝓞 (P.E s)) A.principal.group := A.action
  let : ModuleObj (𝓞 (P.E s)) W.principal.group := W.action
  have signed : A.IsSignedPullback j W := canonicalCMStageOver_signedPullback_between P s R.le_chartField j
  have cart : IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap (ringOfIntegersIncl j)) π := signed.choose_spec.1
  have line : W.principal.line.picClass = Pic.pull π.left A.principal.line.picClass := signed.choose_spec.2.1
  exact ⟨emb.of_isPullback cart.1,
    (congrArg (Pic.pull π.left) cls).trans
      ((map_nsmul (Pic.pull π.left) d R.chartStage.principal.line.picClass).trans
        (congrArg (d • ·) line.symm))⟩

/-- At any further coefficient field, the projective coordinates obtained
through the selected model field equal the direct chart-field coordinates,
with their given index set and transition functions. -/
theorem _root_.ERH.JointStageRealization.chartProjectiveCoordinates_through_model
    {P : Parameters k} {s : ℕ} (R : JointStageRealization P s) {J : Type} {d : ℕ}
    (B : LineBundle R.chartStage.principal.group.left J) (emb : B.IsProjEmbedding R.chartStage.principal.group.hom)
    (cls : B.picClass = d • R.chartStage.principal.line.picClass)
    (K : IntermediateField ℚ ℂ) [NumberField K] (l : R.model.K ≤ K) :
    let f := (canonicalCMStageOver_signedPullback_between P s R.le_chartField R.chartField_le_modelK).choose.left
    let g := (canonicalCMStageOver_signedPullback_between P s R.le_modelK l).choose.left
    let h := (canonicalCMStageOver_signedPullback_between P s R.le_chartField (R.chartField_le_modelK.trans l)).choose.left
    let G := canonicalCMStageOver P s K (R.le_modelK.trans l)
    (B.pull f).pull g = B.pull h ∧ ((B.pull f).pull g).IsProjEmbedding G.principal.group.hom ∧
      ((B.pull f).pull g).picClass = d • G.principal.line.picClass := by
  intro f g h G
  have triangle : g ≫ f = h := canonicalCMStageOver_signedProjection_comp P s R.le_chartField R.chartField_le_modelK l
  have eqn : (B.pull f).pull g = B.pull h := (B.pull_comp ..).symm.trans (congrArg B.pull triangle)
  exact ⟨eqn,eqn ▸ R.pull_chartProjectiveCoordinates B emb cls K (R.chartField_le_modelK.trans l)⟩

/-- One finite set of projective coordinates for the signed line, chosen over
the chart field before any further coefficient field is specified. Pulling its
model-field presentation to an overfield gives the direct presentation there. -/
theorem _root_.ERH.JointStageRealization.exists_compatibleProjectiveCoordinates
    {P : Parameters k} {s : ℕ} (R : JointStageRealization P s) :
    ∃ (d : ℕ) (_ : 0 < d) (J : Type) (_ : Finite J) (B : LineBundle R.chartStage.principal.group.left J),
      let π := (canonicalCMStageOver_signedPullback_between P s R.le_chartField R.chartField_le_modelK).choose.left
      B.IsProjEmbedding R.chartStage.principal.group.hom ∧ B.picClass = d • R.chartStage.principal.line.picClass ∧
      (B.pull π).IsProjEmbedding R.modelStage.principal.group.hom ∧
      (B.pull π).picClass = d • R.modelStage.principal.line.picClass ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (l : R.model.K ≤ K),
        let G := canonicalCMStageOver P s K (R.le_modelK.trans l)
        let f := (canonicalCMStageOver_signedPullback_between P s R.le_modelK l).choose.left
        let g := (canonicalCMStageOver_signedPullback_between P s R.le_chartField (R.chartField_le_modelK.trans l)).choose.left
        (B.pull π).pull f = B.pull g ∧ ((B.pull π).pull f).IsProjEmbedding G.principal.group.hom ∧
          ((B.pull π).pull f).picClass = d • G.principal.line.picClass := by
  obtain ⟨d, pos, embeddings⟩ := canonicalCMStageOver_globalProjectivePower P s
  obtain ⟨J, fin, B, emb, cls⟩ := embeddings R.chartField R.le_chartField
  obtain ⟨modelEmb, modelClass⟩ := R.pull_chartProjectiveCoordinates B emb cls R.model.K R.chartField_le_modelK
  exact ⟨d, pos, J, fin, B, emb, cls, modelEmb, modelClass, fun K _ l ↦
    R.chartProjectiveCoordinates_through_model B emb cls K l⟩

/-- The finite integral embedding, tangents and good-prime readings required
by the production divisibility caller on the actual selected family. -/
theorem _root_.ERH.JointStageRealization.physicalDivisibilityStageData (P : Parameters k) (s : ℕ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := R.modelStage
    ∃ (J : Type) (_ : Finite J) (d : ℕ) (B : LineBundle G.principal.group.left J)
      (_ : B.IsProjEmbedding G.principal.group.hom) (_ : B.picClass = d • G.principal.line.picClass),
      G.HasIntegralMarkedTangents (T := R.model) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬SplitsCompletely P.F p → ¬p ∣ P.q₁ s → p ≠ P.d →
        DivisibilityAssembly.HasGoodPrimeMarkedStageData (p := p) R.model G G.parallelogram
          (DivisibilityAssembly.hasMarkedThetaPowers_of_stage G) := by
  intro R G
  obtain ⟨d, _, J, fin, B, _, _, modelEmb, modelClass, _⟩ := R.exists_compatibleProjectiveCoordinates
  obtain ⟨tangents,good⟩ := R.modelStage_physicalDivisibilityData
    (JointStageRealization.exists_physical P s).choose_spec.1
  exact ⟨J,fin,d,_,modelEmb,modelClass,tangents,fun p _ _ _ ↦ good p⟩

open New.Variety in
/-- Two global coprime multiplication pullbacks embed the signed line on the
selected model. They work simultaneously at all its finite readings. -/
theorem _root_.ERH.JointStageRealization.physicalGlobalIntegralLieReadings (P : Parameters k) (s : ℕ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := R.modelStage
    G.principal.HasGlobalIntegralLieReadings (P := P) G.uniformisation G.parallelogram R.model.s_upper := by
  intro R G
  obtain ⟨n,embeddings⟩ := canonicalCMStageOver_eventualProjectivePowers P s
  have embed (q : ℕ) (hq : n ≤ q^2) :
      ∃ (J : Type) (_ : Finite J) (L : LineBundle G.principal.group.left J),
        L.IsProjEmbedding G.principal.group.hom ∧ L.picClass = (G.principal.line.pull (q • 𝟙 G.principal.group).left).picClass := by
    obtain ⟨J,fin,B,emb,cls⟩ := embeddings _ hq R.chartField R.le_chartField
    obtain ⟨modelEmb,modelClass⟩ := R.pull_chartProjectiveCoordinates B emb cls R.model.K R.chartField_le_modelK
    have square := LineBundle.picClass_eq_iff.mpr
      (exists_cubical_frame G.principal.group G.principal.line G.principal.rigidified G.parallelogram q)
    rw [LineBundle.picClass_pow] at square
    exact ⟨J,fin,_,modelEmb,modelClass.trans square⟩
  obtain ⟨I,finI,L,embL,cL⟩ := embed (n+1) (by nlinarith)
  obtain ⟨J,finJ,N,embN,cN⟩ := embed (n+2) (by nlinarith)
  obtain ⟨_,_,_,_,embedding,line,tangents,_⟩ := JointStageRealization.physicalDivisibilityStageData P s
  obtain ⟨act,cm,readings⟩ := G.integralLieReadings_of_globalProjectivePower_and_integralTangents
    (DivisibilityAssembly.hasMarkedThetaPowers_of_stage G) embedding line tangents
  refine ⟨act,I,J,finI,finJ,n+1,n+2,Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _),
    L,embL,cL,N,embN,cN,cm,?_⟩
  intro p _ _
  obtain ⟨_,_,_,_,_,_,_,lie⟩ := readings p
  exact lie

/-- The finite integral presentation gives the marked Lie readings on the
chosen model at every finite place, including the primes of bad discriminant. -/
theorem _root_.ERH.JointStageRealization.physicalIntegralLieReadings (P : Parameters k) (s : ℕ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := R.modelStage
    G.principal.HasIntegralLieReadings (P := P) G.uniformisation G.parallelogram R.model.s_upper :=
  (JointStageRealization.physicalGlobalIntegralLieReadings P s).hasIntegralLieReadings

/-- D1 and D2 for the very model returned by the installed physical-origin
factory and its split sections. -/
theorem PhysicalSplitStageReadings.jointStageDivisibility {P : Parameters k} {s : ℕ}
    (r : PhysicalSplitStageReadings P s) :
    let R := r.exists_jointRealization.choose
    R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ P.q₁ s → p ≠ P.d →
        DivisibilityAssembly.HasGoodPrimeMarkedStageData (p := p) R.model R.modelStage R.modelStage.parallelogram
          (DivisibilityAssembly.hasMarkedThetaPowers_of_stage R.modelStage) :=
  r.exists_jointRealization.choose.modelStage_physicalDivisibilityData r.exists_jointRealization.choose_spec.1

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat New.Arakelov PointFn

open New.MarkedFrame in
/-- Every centered parameter of the selected model is integral on the full
closed exit polydisk at every finite reading. -/
theorem _root_.ERH.JointStageRealization.physicalParameters_on_exitDisk (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (r : P.Φ s → ℂ)
    (hr : ∀ j, ‖ιₚ (r j)‖ ≤ ‖(P.exists_splitWildExitScale s p j).choose‖) :
    let R := (JointStageRealization.exists_physical P s).choose
    ∀ j, ((R.model.X j).map (ιₚ.comp R.model.K.val.toRingHom)).rescale (fun i ↦ ιₚ (r i)) ∈ seriesToCp.range := by
  intro R j
  let G := R.modelStage
  let I := P.Φ s × Unit
  let x (v : I → ℂ) (q : I) := (r q.1 * R.model.s_upper q.1) * v q
  have tan := (R.modelStage_physicalDivisibilityData (JointStageRealization.exists_physical P s).choose_spec.axes).1
  have exitDisk := DivisibilityAssembly.hasSplitWildOriginDisk_of_integralMarkedTangents (p := p) R.model G tan
  have disk : Nonempty (IntegralMarkedDisk p (fun v ↦ (G.chart.integralChartPoint (p := p) (x v)).left)) := by
    simpa only [one_mul] using exitDisk.prescribedDisk r
      (fun l ↦ (hr l).trans_eq (P.exists_splitWildExitScale s p l).choose_spec) (fun _ ↦ 1) (fun _ ↦ by simp)
  let D := disk.some
  obtain ⟨_,V,z,_,_,_,land,_,readX⟩ := R.exists_modelStage_originChart
  let y := (G.chart.originDisk x D).point
  have inside : LandsIn y V := by
    apply ERH.GeometricSuppliers.landsIn_formalPoint_of_constantSection
    rw [show specMap constantCoeff ≫ y = _ from G.chart.originDisk_constantCoeff_eq_origin x
      (funext fun q ↦ mul_zero _) D]
    exact land.comp _
  let f (w : I → ℂ) := ofSection (z j) (of ℂ) (G.chart.point w)
  let H := rename (Prod.fst : I → P.Φ s) (ofSection (z j) _ y)
  let σ := (embValRing (p := p)).subtype
  let d (v : P.Φ s → ℂ) (c : ℂ) := x (fun q ↦ c * v q.1)
  have raw (v : P.Φ s → ℂ) : alongLine v (H.map σ) = taylorAtZero (fun c ↦ f (d v c)) := by
    have line := ((G.chart.originDisk x D).reads (ofSection (z j)) (isRegularOn_ofSection _) inside (fun q ↦ v q.1)).2
    change alongLine v ((rename Prod.fst _).map σ) = _
    rw [← rename_map,alongLine_eq_subst,Cubical.subst_rename Prod.fst
      (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_linearSeries _))]
    exact (alongLine_eq_subst _ _).symm.trans line
  have origin : σ (constantCoeff H) = f 0 := by
    have value := congrArg PowerSeries.constantCoeff (raw 0)
    rw [constantCoeff_alongLine,constantCoeff_map,constantCoeff_taylorAtZero] at value
    exact value.trans (congrArg f (funext fun q ↦ by simp [d,x]))
  let Q := H - C (constantCoeff H)
  have eqn : Q.map σ = ((R.model.X j).map R.model.K.val.toRingHom).rescale r := by
    apply eq_of_forall_alongLine
    intro v
    have actual := readX j (r * v)
    change alongLine (r * v) _ = taylorAtZero (fun c ↦ f (fun q ↦ R.model.s_upper q.1 * (c * (r * v) q.1)) - f 0) at actual
    rw [alongLine_rescale,actual]
    have path (c : ℂ) : (fun q : I ↦ R.model.s_upper q.1 * (c * (r * v) q.1)) = d v c :=
      funext fun q ↦ by dsimp [d,x]; ring
    simp_rw [path]
    have analytic := ((G.chart.originDisk x D).reads (ofSection (z j)) (isRegularOn_ofSection _) inside (fun q ↦ v q.1)).1
    change AnalyticAt ℂ (fun c ↦ f (d v c)) 0 at analytic
    have centered : AnalyticAt ℂ (fun c ↦ f (d v c) - f 0) 0 := analytic.sub analyticAt_const
    change alongLine v ((H - C (constantCoeff H)).map σ) = _
    rw [map_sub,map_C,map_sub,alongLine_C,raw,origin,sub_eq_iff_eq_add,
      ← taylorAtZero_const (f 0),← taylorAtZero_add centered (analyticAt_const (v := f 0))]
    exact congrArg taylorAtZero (funext fun c ↦ (sub_add_cancel _ _).symm)
  refine ⟨Q.map (Parameters.embValRingToValRingCp (p := p)),?_⟩
  have finiteReading := congrArg (MvPowerSeries.map ιₚ) eqn
  rw [map_rescale,MvPowerSeries.map_map] at finiteReading
  change (Q.map _).map (valRingCp p).subtype = _
  rw [MvPowerSeries.map_map]
  rw [MvPowerSeries.map_map] at finiteReading
  exact finiteReading

/-- The coefficient of a model parameter at a multi-index is bounded by the
reciprocal product of the exact exit radii at that index. -/
theorem _root_.ERH.JointStageRealization.physicalParameter_exitCoefficientBound
    (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let R := (JointStageRealization.exists_physical P s).choose
    ∀ (j : P.Φ s) (d : P.Φ s →₀ ℕ),
      d.prod (fun i e ↦ ‖(P.exists_splitWildExitScale s p i).choose‖ ^ e) *
        ‖(ιₚ.comp R.model.K.val.toRingHom : R.model.K →+* ℂ_[p]) (coeff d (R.model.X j))‖ ≤ 1 := by
  intro R j d
  obtain ⟨r,hr⟩ := P.exists_complex_splitWildExitScale s p 0
  have radius (i : P.Φ s) : ‖ιₚ (r i)‖ = ‖(P.exists_splitWildExitScale s p i).choose‖ := by
    simpa only [Pi.zero_apply,Rat.cast_zero,sub_zero,(P.exists_splitWildExitScale s p i).choose_spec] using (hr i).2
  have integral := JointStageRealization.physicalParameters_on_exitDisk P s p r (fun i ↦ (radius i).le) j
  have bound := (New.Raynaud.mem_range_seriesToCp_iff.mp integral) d
  simpa only [coeff_rescale,coeff_map,norm_mul,Finsupp.prod,norm_prod,norm_pow,radius] using bound

/-- The physical coordinates remain integral for arbitrary local scales in
the closed exit polydisk, including zero and nonalgebraic local scales. -/
theorem _root_.ERH.JointStageRealization.physicalParameters_integral_at_localScales
    (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ_[p])
    (ht : ∀ i, ‖t i‖ ≤ ‖(P.exists_splitWildExitScale s p i).choose‖) :
    let R := (JointStageRealization.exists_physical P s).choose
    ∀ j, ((R.model.X j).map (ιₚ.comp R.model.K.val.toRingHom)).rescale t ∈ seriesToCp.range := by
  intro R j
  apply New.Raynaud.mem_range_seriesToCp_iff.mpr
  intro d
  rw [coeff_rescale,coeff_map,norm_mul,Finsupp.prod,norm_prod]
  simp only [norm_pow]
  refine le_trans (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ ?_ ?_) (norm_nonneg _))
    (JointStageRealization.physicalParameter_exitCoefficientBound P s p j d)
  · exact fun i _ ↦ pow_nonneg (norm_nonneg _) _
  · exact fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (ht i) _

/-- The signed algebraic section on the selected model-field formal point
has integral coefficients on the closed exit polydisk at every finite reading. -/
theorem _root_.ERH.JointStageRealization.modelStage_signedSection_integral_at_localScales
    (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ_[p])
    (ht : ∀ j, ‖t j‖ ≤ ‖(P.exists_splitWildExitScale s p j).choose‖) :
    let R := (JointStageRealization.exists_physical P s).choose
    let G := R.modelStage
    let i := canonicalCMStageOver_originIdx P s R.model.K R.le_modelK
    let y := (canonicalCMStageOver_primitiveFormalPoint P s R.model.K R.le_modelK).choose
    ((G.principal.section i _ y).map (ιₚ.comp R.model.K.val.toRingHom)).rescale
        (fun q ↦ t q.1) ∈ seriesToCp.range := by
  intro R G i y
  let α := ιₚ.comp R.model.K.val.toRingHom
  let δ := (IntermediateField.inclusion R.chartField_le_modelK).toRingHom.comp
    (algebraMap (𝓞 R.chartField) R.chartField)
  let e := (Equiv.prodPUnit (P.Φ s)).symm
  let Z := fun j ↦ rename e (R.model.X j)
  have hZ (j : P.Φ s) : constantCoeff (Z j) = 0 :=
    (constantCoeff_rename ..).trans (R.model.hX₀ j)
  have hH : WildThetaDisc.IntegralCoeffs (R.integralVacuumSectionSeries.map (α.comp δ)) := by
    intro d
    rw [coeff_map]
    exact (ringOfIntegersToValRingCp p (coeff d R.integralVacuumSectionSeries)).property
  have signed : G.principal.section i _ y = (R.integralVacuumSectionSeries.map δ).subst Z :=
    JointStageRealization.modelStage_signedSectionCoefficient P s
  rw [signed, map_subst (hasSubst_of_constantCoeff_zero hZ), MvPowerSeries.map_map]
  apply New.Raynaud.mem_range_seriesToCp_iff.mpr
  apply (WildThetaDisc.integralCoeffs_rescale_subst_of_cartier hH
    (fun j ↦ (constantCoeff_map ..).trans (by rw [hZ, map_zero])) ?_).1
  intro j
  obtain ⟨Y, hY⟩ := JointStageRealization.physicalParameters_integral_at_localScales P s p t ht j
  apply New.Raynaud.mem_range_seriesToCp_iff.mp
  refine ⟨rename e Y, ?_⟩
  change (rename e Y).map (valRingCp p).subtype = rescale _ ((rename e (R.model.X j)).map α)
  rw [← rename_map, ← rename_map]
  change rename e (seriesToCp Y) = _
  rw [hY]
  exact ERH.rename_rescale e t ((R.model.X j).map α)

end

/-- In any centered formal chart, the coefficient of the primitive signed section is the integral
origin expansion evaluated at the readings of the physical coordinates in that same chart. -/
theorem _root_.ERH.JointStageRealization.modelStage_signedSection_in_integralChart
    (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
    (L : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p))
    (hZ : ∀ j, constantCoeff (Z j) = 0) (hL : ∀ j, constantCoeff (L j) = 0) :
    let R := (JointStageRealization.exists_physical P s).choose
    let α := ιₚ.comp R.model.K.val.toRingHom
    let G := R.modelStage
    let i := canonicalCMStageOver_originIdx P s R.model.K R.le_modelK
    let y := (canonicalCMStageOver_primitiveFormalPoint P s R.model.K R.le_modelK).choose
    (∀ j, ((R.model.X j).map α).subst Z = seriesToCp (L j)) →
      ((G.principal.section i _ y).map α).subst (fun q ↦ Z q.1) =
        seriesToCp ((R.integralVacuumSectionSeries.map (ringOfIntegersToValRingCp p)).subst L) := by
  intro R α G i y read
  let δ := (IntermediateField.inclusion R.chartField_le_modelK).toRingHom.comp
    (algebraMap (𝓞 R.chartField) R.chartField)
  let e := (Equiv.prodPUnit (P.Φ s)).symm
  let Y (j : P.Φ s) := rename e (R.model.X j)
  have subY : HasSubst Y := hasSubst_of_constantCoeff_zero
    (fun j ↦ (constantCoeff_rename ..).trans (R.model.hX₀ j))
  have subZ : HasSubst (fun q : P.Φ s × Unit ↦ Z q.1) :=
    hasSubst_of_constantCoeff_zero (fun q ↦ hZ q.1)
  have coords (j : P.Φ s) : ((Y j).map α).subst (fun q ↦ Z q.1) = seriesToCp (L j) := by
    rw [show Y j = _ from rfl, ← rename_map, Cubical.subst_rename _ subZ]
    exact read j
  have signed : G.principal.section i _ y = (R.integralVacuumSectionSeries.map δ).subst Y :=
    JointStageRealization.modelStage_signedSectionCoefficient P s
  rw [signed, map_subst subY, MvPowerSeries.map_map, subst_comp_subst_apply (subY.map α) subZ]
  change _ = ((R.integralVacuumSectionSeries.map (ringOfIntegersToValRingCp p)).subst L).map _
  rw [map_subst (hasSubst_of_constantCoeff_zero hL), MvPowerSeries.map_map]
  exact congrArg ((R.integralVacuumSectionSeries.map (α.comp δ)).subst) (funext coords)

open New.Space in
/-- The same integral reading gives the analytic vacuum jet after multiplication by
the normalized unit, in the very same local formal coordinates. -/
theorem _root_.ERH.JointStageRealization.physicalVacuum_in_integralChart
    (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
    (L : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p))
    (hZ : ∀ j, constantCoeff (Z j) = 0) (hL : ∀ j, constantCoeff (L j) = 0) :
    let R := (JointStageRealization.exists_physical P s).choose
    let α := ιₚ.comp R.model.K.val.toRingHom
    let W := stdSpace (P.E s) Unit
    (∀ j, ((R.model.X j).map α).subst Z = seriesToCp (L j)) →
      ((R.model.U.map α).subst Z) *
        seriesToCp ((R.integralVacuumSectionSeries.map (ringOfIntegersToValRingCp p)).subst L) =
      ((R.model.a • W.jetSeriesPi R.model.s_upper W.vacElem).map ιₚ).subst (fun q ↦ Z q.1) := by
  intro R α W read
  let i := canonicalCMStageOver_originIdx P s R.model.K R.le_modelK
  let y := (canonicalCMStageOver_primitiveFormalPoint P s R.model.K R.le_modelK).choose
  let S := R.modelStage.principal.section i _ y
  let e (j : P.Φ s) := (j, ())
  let z (q : P.Φ s × Unit) := Z q.1
  let v := R.model.K.val.toRingHom
  have sub : HasSubst z := hasSubst_of_constantCoeff_zero (fun q ↦ hZ q.1)
  have alg : (S.map α).subst z = seriesToCp
      ((R.integralVacuumSectionSeries.map (ringOfIntegersToValRingCp p)).subst L) :=
    JointStageRealization.modelStage_signedSection_in_integralChart P s p Z L hZ hL read
  have vacuum : rename e (R.model.U.map v) * S.map v =
      P.vacuumScale s • W.jetSeriesPi (physicalPrimitiveCoordinates P s).scale W.vacElem :=
    signedCoefficient_reads (P := P) (s := s) R.model.K R.le_modelK
  have axes : R.model.s_upper = (physicalPrimitiveCoordinates P s).scale :=
    (JointStageRealization.exists_physical P s).choose_spec.axes
  rw [← alg, R.model_a_eq_vacuumScale, axes, ← vacuum]
  rw [map_mul, subst_mul sub, ← rename_map, MvPowerSeries.map_map, MvPowerSeries.map_map,
    Cubical.subst_rename e sub]
  rfl

open New.Space in
/-- A single integral signed coefficient serves every standard power at any tuple of local
scales in the closed physical exit disk. The normalized analytic vacuum and the chosen model-field frame both read its product. -/
theorem _root_.ERH.JointStageRealization.physicalFrame_integralSignedProduct_at_localScales
    (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (t : P.Φ s → ℂ_[p])
    (ht : ∀ j, ‖t j‖ ≤ ‖(P.exists_splitWildExitScale s p j).choose‖) :
    let R := (JointStageRealization.exists_physical P s).choose
    let α := ιₚ.comp R.model.K.val.toRingHom
    let G := R.modelStage
    let i := canonicalCMStageOver_originIdx P s R.model.K R.le_modelK
    let y := (canonicalCMStageOver_primitiveFormalPoint P s R.model.K R.le_modelK).choose
    let u := (rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map α)).rescale (fun q ↦ t q.1)
    ∃ Q : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
      seriesToCp Q = ((G.principal.section i _ y).map α).rescale (fun q ↦ t q.1) ∧
      ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd],
        let frame := (((R.model.frame.1 V).choose).map α).rescale (fun q ↦ t q.1)
        frame = ((R.model.a ^ Fintype.card n • V.jetSeriesPi R.model.s_upper V.vacElem).map ιₚ).rescale (fun q ↦ t q.1) ∧
        frame = ∏ b : n, rename (fun q : P.Φ s × Unit ↦ (q.1,b)) (u * seriesToCp Q) := by
  intro R α G i y u
  obtain ⟨Q,hQ⟩ := JointStageRealization.modelStage_signedSection_integral_at_localScales P s p t ht
  refine ⟨Q,hQ,?_⟩
  intro n _ _ ε V _
  constructor
  · have analytic := (R.model.frame.1 V).choose_spec
    simpa only [MvPowerSeries.map_map] using congrArg
      (fun H : MvPowerSeries (P.Φ s × n) ℂ ↦ (H.map ιₚ).rescale (fun q ↦ t q.1)) analytic
  let F := rename (fun j : P.Φ s ↦ (j, ())) R.model.U * G.principal.section i _ y
  have reading : (R.model.frame.1 V).choose =
      ∏ b : n, rename (fun q : P.Φ s × Unit ↦ (q.1,b)) F :=
    JointStageRealization.modelStage_frame_eq_signedProduct P s V
  rw [reading, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro b _
  let e (q : P.Φ s × Unit) := (q.1,b)
  have diagonal : ((rename e F).map α).rescale (fun q ↦ t q.1) =
      rename e ((F.map α).rescale (fun q ↦ t q.1)) := by
    rw [← rename_map, rescale_eq_subst, Cubical.subst_rename e (HasSubst.smul_X _),
      rescale_eq_subst, Cubical.rename_subst e (HasSubst.smul_X _)]
    apply congrArg (F.map α).subst
    funext q
    simp [e, smul_eq_C_mul]
  refine diagonal.trans (congrArg (rename e) ?_)
  rw [show F = _ from rfl, map_mul, map_mul, ← rename_map, hQ]

end ERH.VacuumDescent.CubicalFibreModel
