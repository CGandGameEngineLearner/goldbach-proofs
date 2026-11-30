import Lib.CM.EtaleKernelSections
import New.Derivatives.Vacuum.IntegralIdealTorsion
import New.Derivatives.Vacuum.SplitIdealQuotient

/-! # Unique lifting of the marked split conjugate-ideal torsion -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CartesianMonoidalCategory New New.Variety NumberField
open New.GeneralLevelSurj
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Each point annihilated by the conjugate wild ideal on the marked residue fibre
lifts to exactly one section of its ideal kernel over the chosen valuation ring. -/
theorem MarkedPrincipalCMStage.wildIdealSpecialization
    {F : IntermediateField ℚ ℂ} [NumberField F] (G : MarkedPrincipalCMStage P s F)
    (dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G.principal.group.hom)
    (β : 𝓞 P.F) (split : SplitsCompletely (P.E s) p) :
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    let A := placeModel σ host p
    let A₀ := specialFibre σ host p
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    letI : ModuleObj (𝓞 (P.E s)) host.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback (A := host.group) (integralBase σ p)
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
    let J := starIdeal (levelWildIdeal P s (p := p) β)
    let U := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of R))) ⟶ A) J
    let V := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of κ))) ⟶ A₀) J
    ∃ e : U ≃ₗ[𝓞 (P.E s)] V,
      (∀ x : U, specMap (IsLocalRing.residue R) ≫ x.val.left = (e x).val.left ≫ fibreToPlace σ host p) ∧
      ∀ y : V, ∃! x : U, specMap (IsLocalRing.residue R) ≫ x.val.left = y.val.left ≫ fibreToPlace σ host p := by
  let σ := F.val.toRingHom
  let host := G.principal.model G.parallelogram
  let : ModuleObj (𝓞 (P.E s)) host.group := G.action
  let R := embValRing (p := p)
  let : HenselianLocalRing R := CMGoodReduction.henselianLocalRing_valuationSubring R
  let v := integralBase σ p
  let b := specMap (IsLocalRing.residue R)
  let A := placeModel σ host p
  let A₀ := specialFibre σ host p
  let : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback (A := host.group) v
  let : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
  let J := starIdeal (levelWildIdeal P s (p := p) β)
  have ne : levelWildIdeal P s (p := p) β ≠ ⊥ :=
    Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (placeOfEmb (ιₚ.comp (Φ τ))).ne_bot
  obtain ⟨Y, ab, ord, f, _, lf, _, isog, _, _, _, ker⟩ := exists_integralIdealQuotient host.group J (starIdeal_ne_bot ne)
  let q := (Over.pullback v).map f
  obtain ⟨lin, iq, kq⟩ := idealQuotient_pullback f ker v
  have : IsLinear (R := 𝓞 (P.E s)) q := lin
  have : IsIsogeny q := iq
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : LocallyOfFinitePresentation q.left := MorphismProperty.overPullbackMap v f inferInstance
  obtain ⟨a, ha, unram⟩ := G.exists_unramifiedStarWildScalar P s dim β split
  have : Etale q.left := CMGoodReduction.etale_idealIsogeny_of_unramifiedScalar q (fun x hx ↦ (kq x).mp hx) ha unram
  have hv := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := host.group) v
  have h₀ := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := host.group) (residueBase σ p)
  obtain ⟨π, hπ, fac⟩ := IsGroupBaseChange.exists_factorThrough hv h₀ (rfl : b ≫ v = residueBase σ p)
  have proj : π.left = fibreToPlace σ host p := by
    apply pullback.hom_ext
    · exact fac.trans (pullback.lift_fst _ _ _).symm
    · exact π.w.trans (pullback.lift_snd _ _ _).symm
  obtain ⟨e, he⟩ := CMGoodReduction.exists_idealTorsionReductionEquiv hπ q kq
  refine ⟨e, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [he, ← proj, hπ.pullSection_comp]
  · obtain ⟨x, red, unique⟩ := CMGoodReduction.existsUnique_idealTorsionSection hπ q kq y.val y.property
    refine ⟨x, ?_, fun z hz ↦ unique z (hπ.pointEquiv.injective (Over.OverMorphism.ext ?_))⟩
    · rw [← proj, ← red, hπ.pullSection_comp]
    · change (hπ.pullSection z.val).left ≫ π.left = y.val.left ≫ π.left
      rw [hπ.pullSection_comp, proj]
      exact hz

open ERH.CMReciprocity in
/-- Insert the wild CRT coordinate into the conjugate principal division level.
Evaluation at any representative of that coordinate gives its conjugate times
the fixed adelic division generator. -/
theorem exists_adelicWildLabels {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let I := levelWildIdeal P s (p := p) β
    let c := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
    let e := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
    ∃ f : (𝓞 (P.E s) ⧸ I) →+ Submodule.torsionBySet (𝓞 (P.E s)) (AdelicTorsion (P.E s) Unit) (starIdeal I),
      Function.Bijective f ∧ (∀ a x, f (Ideal.Quotient.mk I a * x) = star a • f x) ∧
      ∀ a x, e (Ideal.Quotient.mk 𝔪.ideal a) = ((x,0),0) → (f x).val = star a • divisionGenerator (star c) := by
  let O := 𝓞 (P.E s)
  let I := levelWildIdeal P s (p := p) β
  let q := if p = p₀ then p₁ else p₀
  let J := levelTameIdeal P s β q
  let K := levelDualWildIdeal P s (p := p) β
  let c : O := algebraMap (𝓞 P.F) O β
  let D := Ideal.span ({star c} : Set O)
  let A := AdelicTorsion (P.E s) Unit
  have hc : c ≠ 0 := fun h ↦ 𝔪.ne_bot (by rw [h𝔪, show algebraMap (𝓞 P.F) O β = 0 from h, Ideal.span_singleton_zero])
  have hn : star c ≠ 0 := by simpa using hc
  let d := divisionGenerator (star c)
  let lin : O →ₗ[O] A := LinearMap.toSpanSingleton O A d
  have kernel (a : O) : lin a = 0 ↔ a ∈ D := by
    change a • divisionGenerator (star c) = 0 ↔ a ∈ Ideal.span {star c}
    rw [smul_divisionGenerator_eq_zero_iff a (star c) hn, Ideal.mem_span_singleton]
  let read := D.liftQ lin fun a ha ↦ (kernel a).mpr ha
  have inj : Function.Injective read := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((kernel a).mp hx)
  have hd : D = 𝔪.ideal.map (starRingAut (R := O)) := by
    rw [h𝔪, Ideal.map_span, Set.image_singleton]
    rfl
  let conj := Ideal.quotientEquiv 𝔪.ideal D (starRingAut (R := O)) hd
  let e := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
  let first : (O ⧸ I) →+ ((O ⧸ I) × (O ⧸ J)) × (O ⧸ K) :=
    { toFun := fun x ↦ ((x,0),0), map_zero' := rfl, map_add' := fun x y ↦ by simp }
  let f := read.toAddMonoidHom.comp (conj.toAddMonoidHom.comp (e.symm.toAddMonoidHom.comp first))
  have emb : Function.Injective f :=
    inj.comp (conj.injective.comp (e.symm.injective.comp (fun _ _ h ↦ congrArg (fun t ↦ t.1.1) h)))
  have value (a : O) (x : O ⧸ I) (h : e (Ideal.Quotient.mk 𝔪.ideal a) = ((x,0),0)) :
      f x = star a • d := by
    change read (conj (e.symm (first x))) = _
    rw [show first x = e (Ideal.Quotient.mk 𝔪.ideal a) from h.symm, e.symm_apply_apply]
    rfl
  have onRing (a : O) : e (Ideal.Quotient.mk 𝔪.ideal a) =
      ((Ideal.Quotient.mk I a, Ideal.Quotient.mk J a),Ideal.Quotient.mk K a) := rfl
  have act (a : O) (x : O ⧸ I) : f (Ideal.Quotient.mk I a * x) = star a • f x := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e.symm (first x))
    have rep : e (Ideal.Quotient.mk 𝔪.ideal b) = ((x,0),0) := (congrArg e hb).trans (e.apply_symm_apply (first x))
    rw [value b x rep, ← mul_smul, ← star_mul']
    apply value (a*b)
    rw [map_mul, map_mul, onRing a, rep]
    ext <;> simp
  let S := Submodule.torsionBySet O A (starIdeal I)
  have mem (x : O ⧸ I) : f x ∈ S := by
    apply (Submodule.mem_torsionBySet_iff _ _).2
    intro a
    have zero : Ideal.Quotient.mk I (star (a : O)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_starIdeal_iff.mp a.property)
    simpa [zero] using (act (star (a : O)) x).symm
  let z : (O ⧸ I) →+ S :=
    { toFun := fun x ↦ ⟨f x, mem x⟩, map_zero' := Subtype.ext f.map_zero, map_add' := fun x y ↦ Subtype.ext (f.map_add x y) }
  have ne : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (placeOfEmb (ιₚ.comp (Φ τ))).ne_bot
  have counted : Nat.card S = I.absNorm := by
    simpa [S, A, absNorm_starIdeal] using New.card_torsionBySet_adelicTorsion (n := Unit) (starIdeal_ne_bot ne)
  have : Finite (O ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot _ ne
  have : Finite S := Nat.finite_of_card_ne_zero (counted.trans_ne (by simpa using ne))
  have bij : Function.Bijective z := (Nat.bijective_iff_injective_and_card z).mpr
    ⟨fun _ _ h ↦ emb (congrArg Subtype.val h), (Ideal.absNorm_eq_natCard I).symm.trans counted.symm⟩
  exact ⟨z, bij, fun a x ↦ Subtype.ext (act a x), value⟩

open scoped TensorProduct in
/-- Evaluation on the indicated integral points gives product coordinates for the
base change of every global algebra representing this ideal kernel. -/
def MarkedPrincipalCMStage.HasIntegralKernelCoordinates {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (I : Ideal (𝓞 (P.E s))) {ι : Type}
    (u : ι → (𝟙_ (Over (Spec (.of (embValRing (p := p))))) ⟶
      placeModel F.val.toRingHom (G.principal.model G.parallelogram) p)) : Prop :=
  let V := embValRing (p := p)
  let σ := F.val.toRingHom
  let a := (σ.comp (algebraMap (𝓞 F) F)).codRestrict embValRing.toSubring (norm_ringOfIntegers_le (ιₚ.comp σ))
  letI : Algebra (𝓞 F) V := a.toAlgebra
  let h := integralBase σ p
  let A := G.principal.group
  let X := (Over.pullback h).obj A
  letI : ModuleObj (𝓞 (P.E s)) A := G.action
  letI : ModuleObj (𝓞 (P.E s)) X := New.instModuleObjObjOverSchemePullback (A := A) h
  ∀ (B : CommAlgCat (𝓞 F)) (j : specOver (𝓞 F) B ⟶ A),
    Module.Finite (𝓞 F) B → Module.Flat (𝓞 F) B → IsClosedImmersion j.left → New.Raynaud.RepresentsIdealKernel I j →
    let C := V ⊗[𝓞 F] B
    ∃ (i : specOver V C ⟶ X) (e : C ≃ₐ[V] (ι → V)),
      IsClosedImmersion i.left ∧ New.Raynaud.RepresentsIdealKernel (C := .of V C) I i ∧
      IsPullback i.left (specMap (Algebra.TensorProduct.includeRight : B →ₐ[𝓞 F] C).toRingHom)
        (pullback.fst A.hom h) j.left ∧
      ∀ x, specMap ((Pi.evalAlgHom V (fun _ : ι ↦ V) x).comp e.toAlgHom).toRingHom ≫ i.left = (u x).left

open scoped TensorProduct in
/-- Integral ideal-torsion sections with pairwise distinct specializations split the
actual coordinate algebra as soon as their number is the absolute ideal norm. -/
theorem MarkedPrincipalCMStage.integralKernelCoordinates {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (I : Ideal (𝓞 (P.E s))) (hI : I ≠ ⊥) {ι : Type} [Fintype ι]
    (card : Fintype.card ι = I.absNorm) :
    let σ := F.val.toRingHom
    let A := G.principal.group
    let h := integralBase σ p
    let X := (Over.pullback h).obj A
    letI : ModuleObj (𝓞 (P.E s)) A := G.action
    letI : ModuleObj (𝓞 (P.E s)) X := New.instModuleObjObjOverSchemePullback (A := A) h
    ∀ u : ι → Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of (embValRing (p := p))))) ⟶ X) I,
      Function.Injective (fun x ↦ specMap (IsLocalRing.residue (embValRing (p := p))) ≫ (u x).val.left) →
        G.HasIntegralKernelCoordinates P s I (fun x ↦ (u x).val) := by
  intro σ A h X
  let V := embValRing (p := p)
  let a := (σ.comp (algebraMap (𝓞 F) F)).codRestrict embValRing.toSubring (norm_ringOfIntegers_le (ιₚ.comp σ))
  let : Algebra (𝓞 F) V := a.toAlgebra
  let : ModuleObj (𝓞 (P.E s)) A := G.action
  intro u sep B j fin flat closed rep
  let C := V ⊗[𝓞 F] B
  have : Mono j := Over.mono_of_mono_left j
  let : Algebra (𝓞 F) ℂ := (σ.comp (algebraMap (𝓞 F) F)).toAlgebra
  have rank (v : PrimeSpectrum (𝓞 F)) := (rep.rankAtStalk_eq_card ℂ v).trans (G.card_idealTorsion I hI)
  obtain ⟨i, hi, square⟩ := rep.baseChange (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) h)
  have : Module.Free V C := Module.free_of_flat_of_isLocalRing
  have dim := (Module.rankAtStalk_baseChange (M := B) (⊥ : PrimeSpectrum V)).trans (rank _)
  rw [Module.rankAtStalk_eq_finrank_of_free] at dim
  obtain ⟨e, coords⟩ := hi.splitBySections u sep (dim.trans card.symm)
  exact ⟨i, e, MorphismProperty.of_isPullback square.flip closed, hi, square, coords⟩

open ERH.CMReciprocity in
/-- The first CRT coordinate has a unique integral lift of its marked complex
point and reduces to the corresponding point of the conjugate wild kernel. -/
def MarkedPrincipalCMStage.HasSplitCRTMarking {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F)
    {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) : Prop :=
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let A := placeModel σ host p
    let A₀ := specialFibre σ host p
    let I := levelWildIdeal P s (p := p) β
    let c := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
    let crt := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
    letI : ModuleObj (𝓞 (P.E s)) host.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback (A := host.group) (integralBase σ p)
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase σ p)
    let U := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of R))) ⟶ A) (starIdeal I)
    let V := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of κ))) ⟶ A₀) (starIdeal I)
    ∃ (u : (𝓞 (P.E s) ⧸ I) →+ U) (v : (𝓞 (P.E s) ⧸ I) →+ V),
      Function.Bijective u ∧ Function.Bijective v ∧
      (∀ a x, u (Ideal.Quotient.mk I a * x) = star a • u x) ∧
      (∀ a x, v (Ideal.Quotient.mk I a * x) = star a • v x) ∧
      (∀ a x, crt (Ideal.Quotient.mk 𝔪.ideal a) = ((x,0),0) → ∀ t : U, t = u x ↔
        ValuativeArc.genericPt (O := R) ≫ t.val.left ≫ pullback.fst host.group.hom (integralBase σ p) =
          (markedTorsionPoint (M := host) G.uniformisation G.lattice (star a • divisionGenerator (star c))).left) ∧
      (∀ x (t : U), t = u x ↔ specMap (IsLocalRing.residue R) ≫ t.val.left =
        (v x).val.left ≫ fibreToPlace σ host p) ∧
      G.HasIntegralKernelCoordinates P s (starIdeal I) (fun x ↦ (u x).val)

/-- Conjugating CRT representatives and specializing their unique integral
extensions gives the prescribed bijections at a split place. -/
theorem MarkedPrincipalCMStage.crtWildSpecialization {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F)
    (dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G.principal.group.hom)
    {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    G.HasSplitCRTMarking P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 := by
  let I := levelWildIdeal P s (p := p) β
  have ne : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (placeOfEmb (ιₚ.comp (Φ τ))).ne_bot
  obtain ⟨f, hf, scal, eval⟩ := exists_adelicWildLabels P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
  obtain ⟨lift, eqn⟩ := G.integralAdelicIdealTorsion p (starIdeal I) (starIdeal_ne_bot ne)
  have split : SplitsCompletely (P.E s) p := hp_lvl.elim (fun h ↦ h ▸ hspl₀) (fun h ↦ h ▸ hspl₁)
  obtain ⟨red, comm, unique⟩ := G.wildIdealSpecialization P s dim β split
  let u := lift.toAddMonoidHom.comp f
  let v := red.toAddMonoidHom.comp u
  have act (a : 𝓞 (P.E s)) (x : 𝓞 (P.E s) ⧸ I) : u (Ideal.Quotient.mk I a * x) = star a • u x := by
    change lift (f _) = star a • lift (f x)
    rw [scal, map_smul]
  let σ := F.val.toRingHom
  let host := G.principal.model G.parallelogram
  let R := embValRing (p := p)
  have rs (x : 𝓞 (P.E s) ⧸ I) (t : _) : t = u x ↔ specMap (IsLocalRing.residue R) ≫ t.val.left =
      (v x).val.left ≫ fibreToPlace σ host p := by
    constructor
    · rintro rfl
      exact comm (u x)
    · intro h
      exact (unique (v x)).unique h (comm (u x))
  have distinct : Function.Injective fun x ↦ specMap (IsLocalRing.residue R) ≫ (u x).val.left := by
    intro x y h
    exact (lift.injective.comp hf.injective) ((rs y (u x)).mpr (h.trans ((rs y (u y)).mp rfl)))
  let : Finite (𝓞 (P.E s) ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot _ ne
  let : Fintype (𝓞 (P.E s) ⧸ I) := Fintype.ofFinite _
  have card : Fintype.card (𝓞 (P.E s) ⧸ I) = (starIdeal I).absNorm := by
    rw [absNorm_starIdeal, Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
  have ge := G.integralKernelCoordinates P s (starIdeal I) (starIdeal_ne_bot ne) card u distinct
  refine ⟨u, v, lift.bijective.comp hf, red.bijective.comp (lift.bijective.comp hf), act, ?_, ?_, rs, ge⟩
  · intro a x
    change red (u _) = star a • red (u x)
    rw [act, map_smul]
  · intro a x rep t
    change t = lift (f x) ↔ _
    rw [← eval a x rep]
    exact eqn (f x) t

end ERH.VacuumDescent.CubicalFibreModel
