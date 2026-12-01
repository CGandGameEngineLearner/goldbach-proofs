import Lib.Tate.Adele.BaseChange.FiniteMap
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Lib.CM.EtaleKernelSections
import Lib.Shimura.AbelianScheme.CMCompletedGoodOpen
import Lib.Shimura.WeakNeron.TorsionDegree.FiniteKernel
import New.Derivatives.Divisibility.MarkedTorsionSpecialization
import New.Derivatives.Vacuum.CMIdealQuotient
import New.Derivatives.Vacuum.GeneralLevelSurj
import New.Derivatives.Vacuum.MarkedStageIdealKernel

/-! # The étale quotient by the conjugate of the split wild level ideal -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New New.Variety NumberField
open New.GeneralLevelSurj ERH.CMCartierParameters New.Raynaud
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel
variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The common completed algebraically closed valuation ring detects étaleness
of a map over the integers of the finite completion selected by the embedding. -/
theorem etale_completed_of_embedded {F : IntermediateField ℚ ℂ} [NumberField F]
    {X Y : Over (Spec (.of (𝓞 F)))} (f : X ⟶ Y)
    (et : Etale ((Over.pullback (integralBase F.val.toRingHom p)).map f).left) :
    let w := placeOfEmb (ιₚ.comp F.val.toRingHom)
    Etale ((Over.pullback (specMap (algebraMap (𝓞 F) (w.adicCompletionIntegers F)))).map f).left := by
  let σ := ιₚ.comp F.val.toRingHom
  let w := placeOfEmb σ
  let V := w.adicCompletionIntegers F
  let W := valRingCp p
  let e := placeOfEmbExtension σ
  have equiv := valuation_comap_placeOfEmbExtension_isEquiv σ
  let ρ : V →+* W := (e.comp V.subtype).codRestrict W fun x ↦
    equiv.le_one_iff_le_one.mpr x.property
  let : Algebra V W := ρ.toAlgebra
  have : Module.IsTorsionFree V W := Module.isTorsionFree_iff_algebraMap_injective.mpr
    fun a b h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))
  have : IsLocalHom ρ := ⟨fun a ha ↦ by
    apply IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
    apply equiv.eq_one_iff_eq_one.mp
    exact NNReal.coe_injective (isUnit_integer_iff_norm_eq_one.mp ha)⟩
  have ff : ρ.FaithfullyFlat := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let c := specMap ρ
  let v := specMap (algebraMap (𝓞 F) V)
  let t := (ιₚ.comp (embValRing (p := p)).subtype).codRestrict W fun r ↦ r.property
  have comp : c ≫ v = specMap t ≫ integralBase F.val.toRingHom p := by
    unfold c v integralBase specMap
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    exact placeOfEmbExtension_algebraMap σ (a : F)
  let iso := (Over.pullbackComp c v).symm ≪≫ eqToIso (congrArg (fun b : Spec (.of W) ⟶ Spec (.of (𝓞 F)) ↦ Over.pullback b) comp) ≪≫
    Over.pullbackComp (specMap t) (integralBase F.val.toRingHom p)
  let baseChange := Over.pullback v
  let g := baseChange.map f
  have cover : Etale ((Over.pullback c).map g).left := by
    have base : Etale ((Over.pullback (specMap t)).map ((Over.pullback (integralBase F.val.toRingHom p)).map f)).left :=
      MorphismProperty.overPullbackMap (P := @Etale) _ _ et
    let leftMap := ((Over.pullback c).map g).left
    let rightMap := ((Over.pullback (specMap t)).map ((Over.pullback (integralBase F.val.toRingHom p)).map f)).left
    let cmp : Arrow.mk leftMap ≅ Arrow.mk rightMap :=
      Arrow.isoMk ((Over.forget _).mapIso (iso.app X)) ((Over.forget _).mapIso (iso.app Y))
        (congrArg CommaMorphism.left (iso.hom.naturality f)).symm
    have stable : MorphismProperty.IsStableUnderBaseChange (@Etale : MorphismProperty Scheme.{0}) :=
      Etale.etale_isStableUnderBaseChange
    have respects : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{0}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact (MorphismProperty.arrow_mk_iso_iff (P := @Etale) cmp).mpr base
  obtain ⟨flat,surj⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom ρ)).mpr ff
  let b := pullback.fst (baseChange.obj Y).hom c
  have square : IsPullback ((Over.pullback c).map g).left (pullback.fst (baseChange.obj X).hom c) b g.left := by
    apply IsPullback.flip
    apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback (baseChange.obj Y).hom c)
    · rw [show ((Over.pullback c).map g).left ≫ pullback.snd (baseChange.obj Y).hom c =
          pullback.snd (baseChange.obj X).hom c from ((Over.pullback c).map g).w]
      simpa only [Over.w] using IsPullback.of_hasPullback (baseChange.obj X).hom c
    · simp [Over.pullback,g]
  have : Surjective c := surj
  have : Flat c := flat
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) square
    ⟨⟨inferInstanceAs (Surjective (pullback.fst (baseChange.obj Y).hom c)),
      inferInstanceAs (Flat (pullback.fst (baseChange.obj Y).hom c))⟩,
      inferInstanceAs (QuasiCompact (pullback.fst (baseChange.obj Y).hom c))⟩ cover

open scoped TensorProduct in
/-- One global kernel algebra works at every completed DVR. Its tensor product
represents the kernel, has rank the ideal norm, and is étale wherever the isogeny is étale. -/
theorem MarkedPrincipalCMStage.IsIntegralIdealQuotient.completedKernelFamily
    {F : IntermediateField ℚ ℂ} [NumberField F] {G : MarkedPrincipalCMStage P s F}
    {I : Ideal (𝓞 (P.E s))} {Y : Over (Spec (.of (𝓞 F)))}
    [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    {q : G.principal.group ⟶ Y} {r : Y ⟶ G.principal.group}
    (full : G.IsIntegralIdealQuotient I q r) :
    ∃ (B : CommAlgCat (𝓞 F)) (j : specOver (𝓞 F) B ⟶ G.principal.group),
      IsFiniteKernelRing q B j ∧ ∀ w : FinPlace F,
        let V := w.adicCompletionIntegers F
        let v := specMap (algebraMap (𝓞 F) V)
        let qV := (Over.pullback v).map q
        let C := V ⊗[𝓞 F] B
        ∃ i : specOver V C ⟶ (Over.pullback v).obj G.principal.group,
          IsFiniteKernelRing qV (.of V C) i ∧ Module.Free V C ∧ Module.finrank V C = I.absNorm ∧
          IsPullback i.left (specMap (Algebra.TensorProduct.includeRight : B →ₐ[𝓞 F] C).toRingHom)
            (pullback.fst G.principal.group.hom v) j.left ∧ (Etale qV.left → Algebra.Etale V C) := by
  obtain ⟨B,j,_,_,_,_,_,_,fin,flat,closed,_,ker,_,places⟩ := full
  have K : IsFiniteKernelRing q B j :=
    ⟨fin,flat,closed,(ker j).mpr ⟨𝟙 _,Category.id_comp _⟩,fun {_} x h ↦ (ker x).mp h⟩
  refine ⟨B, j, K, fun w ↦ ?_⟩
  let V := w.adicCompletionIntegers F
  let v := specMap (algebraMap (𝓞 F) V)
  let qV := (Over.pullback v).map q
  let C := V ⊗[𝓞 F] B
  obtain ⟨i,closedV,_,_,_,free,rank,kerV,_,cart⟩ := places w
  have KV : IsFiniteKernelRing qV (.of V C) i :=
    ⟨inferInstance, inferInstance, closedV, (kerV i).mpr ⟨𝟙 _,Category.id_comp _⟩,
      fun {_} x h ↦ (kerV x).mp h⟩
  refine ⟨i, KV, free, rank, cart, fun et ↦ ?_⟩
  have : Mono i := Over.mono_of_mono_left i
  have pb : IsPullback i (CartesianMonoidalCategory.toUnit _) qV (AddMonObj.zero : 𝟙_ _ ⟶ _) := by
    refine .mk' KV.comp_eq_zero (fun _ _ _ eq _ ↦ (cancel_mono i).mp eq) ?_
    intro T x y eqn
    obtain ⟨z,hz⟩ := KV.exists_comp_eq x (by rwa [CartesianMonoidalCategory.toUnit_unique y
      (CartesianMonoidalCategory.toUnit T)] at eqn)
    exact ⟨z,hz,CartesianMonoidalCategory.toUnit_unique _ _⟩
  have etC : Etale (specOver V C).hom := MorphismProperty.of_isPullback (pb.map (Over.forget _)) et
  exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp etC)

/-- Two sections of a finite étale affine scheme over a local ring coincide
when their reductions do. This statement concerns the actual evaluation maps. -/
private theorem etale_evaluation_residue_injective {U C : Type} [CommRing U] [IsLocalRing U]
    [CommRing C] [Algebra U C] [Algebra.Etale U C] :
    Function.Injective (fun z : C →ₐ[U] U ↦ (IsLocalRing.residue U).comp z.toRingHom) := by
  intro f g eqn
  let t := specMap (algebraMap U C)
  have : Etale t := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr (inferInstance : Algebra.Etale U C))
  have base : specMap f.toRingHom ≫ t = specMap g.toRingHom ≫ t :=
    (ModelDescent.spMap_comp_eq f.comp_algebraMap).trans (ModelDescent.spMap_comp_eq g.comp_algebraMap).symm
  have same := CMGoodReduction.hom_ext_of_unramified_residue t base
    ((ModelDescent.spMap_comp_eq eqn).trans (ModelDescent.spMap_comp_eq rfl).symm)
  exact AlgHom.ext fun u ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective same)) u

open scoped TensorProduct in
/-- The integral evaluations of all complex ideal-torsion labels split the local
kernel algebra by those very evaluations wherever the completed kernel is étale. -/
theorem MarkedPrincipalCMStage.IsIntegralIdealQuotient.splitByIntegralPoints
    {F T : IntermediateField ℚ ℂ} [NumberField F] {hFT : F ≤ T} {G : MarkedPrincipalCMStage P s F}
    {I : Ideal (𝓞 (P.E s))} (hI : I ≠ ⊥)
    {Y : Over (Spec (.of (𝓞 F)))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    {q : G.principal.group ⟶ Y} {r : Y ⟶ G.principal.group} (full : G.IsIntegralIdealQuotient I q r)
    {B : CommAlgCat (𝓞 F)} {j : specOver (𝓞 F) B ⟶ G.principal.group}
    (points : IntegralKernelPointsOver hFT q B j)
    {U : Type} [CommRing U] [IsLocalRing U] (v : 𝓞 T →+* U) (inj : Function.Injective v) :
    letI := (v.comp (ringOfIntegersIncl hFT)).toAlgebra
    let C := U ⊗[𝓞 F] B
    letI := G.action
    let X := Submodule.torsionBySet (𝓞 (P.E s))
      (Over.mk (complexBase F.val.toRingHom) ⟶ G.principal.group) I
    Module.Finite U C → Module.Free U C → Module.finrank U C = I.absNorm → Algebra.Etale U C →
      ∃ e : C ≃ₐ[U] (X → U), ∀ x : X, ∃ g : B →+* 𝓞 T,
        g.comp (algebraMap (𝓞 F) B) = ringOfIntegersIncl hFT ∧
        complexBase T.val.toRingHom ≫ specMap g ≫ j.left = x.val.left ∧
        ∀ b : B, e (1 ⊗ₜ[𝓞 F] b) x = v (g b) := by
  classical
  let := (v.comp (ringOfIntegersIncl hFT)).toAlgebra
  intro C
  let := G.action
  intro X finite free rank etale
  have size : Nat.card X = I.absNorm := G.card_idealTorsion I hI
  have : Finite X := Nat.finite_of_card_ne_zero (size.trans_ne (by simpa using hI))
  let := Fintype.ofFinite X
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rep, test, _⟩ := full
  have kill (x : X) : x.val ≫ q = 0 := (test _).mpr ((rep _).mpr x.property)
  choose g hbase hread using fun x : X ↦ (points x.val (kill x)).exists
  let a (x : X) : B →ₐ[𝓞 F] U :=
    { (v.comp (g x)) with commutes' := fun u ↦ congrArg v (RingHom.congr_fun (hbase x) u) }
  let ev (x : X) : C →ₐ[U] U :=
    Algebra.TensorProduct.lift (AlgHom.id U U) (a x) fun _ _ ↦ Commute.all _ _
  have entry (x : X) (b : B) : ev x (1 ⊗ₜ[𝓞 F] b) = v (g x b) :=
    (Algebra.TensorProduct.lift_tmul (AlgHom.id U U) (a x) (fun _ _ ↦ Commute.all _ _) (1 : U) b).trans
      (by rw [map_one, one_mul]; rfl)
  have distinct : Function.Injective ev := by
    intro x y he
    have eqg : g x = g y := RingHom.ext fun b ↦ inj ((entry x b).symm.trans
      ((congrArg (fun f : C →ₐ[U] U ↦ f (1 ⊗ₜ[𝓞 F] b)) he).trans (entry y b)))
    exact Subtype.ext (Over.OverMorphism.ext ((hread x).symm.trans (eqg ▸ hread y)))
  obtain ⟨e, reading⟩ := exists_algEquiv_pi_of_residue_separates ev
    (etale_evaluation_residue_injective.comp distinct) (rank.trans (size.symm.trans Nat.card_eq_fintype_card))
  exact ⟨e, fun x ↦ ⟨g x, hbase x, hread x, fun b ↦ (reading x _).trans (entry x b)⟩⟩

open GroundTheory.Global in
open scoped TensorProduct in
/-- At every place of the common field over the prescribed finite place, the
kernel algebra is the product indexed by the original complex torsion points.
Projection onto each factor is evaluation at its descended integral point. -/
theorem MarkedPrincipalCMStage.IsIntegralIdealQuotient.splitAtPlacesOver
    {F T : IntermediateField ℚ ℂ} [NumberField F] [NumberField T] {hFT : F ≤ T}
    {G : MarkedPrincipalCMStage P s F} {I : Ideal (𝓞 (P.E s))} (hI : I ≠ ⊥)
    {Y : Over (Spec (.of (𝓞 F)))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    {q : G.principal.group ⟶ Y} {r : Y ⟶ G.principal.group} (full : G.IsIntegralIdealQuotient I q r)
    {B : CommAlgCat (𝓞 F)} {j : specOver (𝓞 F) B ⟶ G.principal.group} (ker : IsFiniteKernelRing q B j)
    (points : IntegralKernelPointsOver hFT q B j) (w : FinPlace F) (u : FinPlace T)
    (above : u.asIdeal.comap (ringOfIntegersIncl hFT) = w.asIdeal) :
    let V := w.adicCompletionIntegers F
    let D := V ⊗[𝓞 F] B
    let U := u.adicCompletionIntegers T
    let v := algebraMap (𝓞 T) U
    letI := (v.comp (ringOfIntegersIncl hFT)).toAlgebra
    let C := U ⊗[𝓞 F] B
    letI := G.action
    let X := Submodule.torsionBySet (𝓞 (P.E s))
      (Over.mk (complexBase F.val.toRingHom) ⟶ G.principal.group) I
    Module.Free V D → Module.finrank V D = I.absNorm → Algebra.Etale V D →
      ∃ e : C ≃ₐ[U] (X → U), ∀ x : X, ∃ g : B →+* 𝓞 T,
        g.comp (algebraMap (𝓞 F) B) = ringOfIntegersIncl hFT ∧
        complexBase T.val.toRingHom ≫ specMap g ≫ j.left = x.val.left ∧
        ∀ b : B, e (1 ⊗ₜ[𝓞 F] b) x = v (g b) := by
  intro V D U v
  let := (v.comp (ringOfIntegersIncl hFT)).toAlgebra
  intro C
  let := G.action
  intro X free rank et
  let : Algebra F T := (IntermediateField.inclusion hFT).toRingHom.toAlgebra
  have : u.asIdeal.LiesOver w.asIdeal := ⟨above.symm⟩
  let b := SemiLocal.completionMap w u
  let φ : V →+* U := (b.comp (w.adicCompletionIntegers F).subtype).codRestrict (u.adicCompletionIntegers T)
    fun x ↦ AdeleBaseChange.mapsTo_completionMap w u x.property
  let := φ.toAlgebra
  have : IsScalarTower (𝓞 F) V U := IsScalarTower.of_algebraMap_eq fun x ↦
    Subtype.ext (SemiLocal.completionMap_algebraMap w u (x : F)).symm
  have : Module.Finite (𝓞 F) B := ker.finite
  let cmp := Algebra.TensorProduct.cancelBaseChange (𝓞 F) V U U B
  have : Module.Free U C := Module.Free.of_equiv cmp.toLinearEquiv
  have : Algebra.Etale U C := Algebra.Etale.of_equiv cmp
  have deg : Module.finrank U C = I.absNorm :=
    cmp.symm.toLinearEquiv.finrank_eq.trans ((Module.finrank_baseChange ..).trans rank)
  have inject : Function.Injective v := fun a b h ↦ RingOfIntegers.ext
    ((algebraMap T (u.adicCompletion T)).injective (congrArg Subtype.val h))
  exact full.splitByIntegralPoints P s hI points v inject inferInstance inferInstance deg inferInstance

/-- Reduction at the actual finite residue field identifies the integral and residue
ideal-torsion sections by restriction of sections on the completed stage. -/
def MarkedPrincipalCMStage.HasCompletedTorsionReduction
    {F : IntermediateField ℚ ℂ} [NumberField F] (G : MarkedPrincipalCMStage P s F)
    (w : FinPlace F) (J : Ideal (𝓞 (P.E s))) : Prop :=
  let V := w.adicCompletionIntegers F
  let κ := IsLocalRing.ResidueField V
  let b := specMap (algebraMap (𝓞 F) V)
  let red := specMap (IsLocalRing.residue V)
  letI := G.action
  let A := (Over.pullback b).obj G.principal.group
  let A₀ := (Over.pullback red).obj A
  let H := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) red
  let U := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of V))) ⟶ A) J
  let U₀ := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of κ))) ⟶ A₀) J
  ∃ e : U ≃ₗ[𝓞 (P.E s)] U₀, ∀ x : U, (e x).val = H.pullSection x.val

theorem MarkedPrincipalCMStage.IsIntegralIdealQuotient.completedTorsionReduction
    {F : IntermediateField ℚ ℂ} [NumberField F] {G : MarkedPrincipalCMStage P s F}
    {J : Ideal (𝓞 (P.E s))} {Y : Over (Spec (.of (𝓞 F)))}
    [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y] {q : G.principal.group ⟶ Y} {r : Y ⟶ G.principal.group}
    (full : G.IsIntegralIdealQuotient J q r) (w : FinPlace F)
    (et : Etale ((Over.pullback (specMap (algebraMap (𝓞 F) (w.adicCompletionIntegers F)))).map q).left) :
    G.HasCompletedTorsionReduction P s w J := by
  let V := w.adicCompletionIntegers F
  let b := specMap (algebraMap (𝓞 F) V)
  let red := specMap (IsLocalRing.residue V)
  let := G.action
  let A := (Over.pullback b).obj G.principal.group
  let H := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) red
  have : IsAdicComplete (IsLocalRing.maximalIdeal V) V := ModelDescent.isAdicComplete_completionIntegers w
  have : HenselianLocalRing V := ⟨fun f hf a ha hu ↦ HenselianRing.is_henselian f hf a ha (hu.map _)⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, atPlace⟩ := full
  obtain ⟨_, _, _, _, represents, _, _, kernel, _, _⟩ := atPlace w
  exact CMGoodReduction.exists_idealTorsionReductionEquiv H ((Over.pullback b).map q)
    fun x ↦ (kernel x).trans (represents x)

/-- The conjugate wild ideal contains a scalar congruent to one at every CM-type prime. -/
theorem exists_unitMultiplier_starWildIdeal (β : 𝓞 P.F) (split : SplitsCompletely (P.E s) p) :
    ∃ a ∈ starIdeal (levelWildIdeal P s (p := p) β),
      ∀ τ : P.Φ s, a - 1 ∈ (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal := by
  let w (i : P.Φ s) := placeOfEmb (ιₚ.comp (Φ i))
  let S := Finset.univ.image w
  let H : Ideal (𝓞 (P.E s)) := ∏ v ∈ S, v.asIdeal
  have cop : H ⊔ starIdeal H = ⊤ := (splitsCompletely_cmHalfPlaces_spec (E := P.E s) split).2.2.2.2
  have full : H = ∏ i : P.Φ s, (w i).asIdeal :=
    Finset.prod_image (fun _ _ _ _ e ↦ (splitsCompletely_finPlacesAbove_props (E := P.E s) split).1 e)
  have sub : H ≤ levelWildIdeal P s (p := p) β := by
    rw [full, ← Finset.prod_sdiff (Finset.subset_univ (ERH.levelDefect P s (p := p) β))]
    exact Ideal.mul_le_right
  have mem : (1 : 𝓞 (P.E s)) ∈ H ⊔ starIdeal H := cop ▸ Submodule.mem_top
  obtain ⟨x, hx, a, ha, sum⟩ := Submodule.mem_sup.mp mem
  refine ⟨a, (Ideal.map_mono sub : starIdeal H ≤ _) ha, fun τ ↦ ?_⟩
  have h : H ≤ (w τ).asIdeal := by
    rw [full, ← Finset.mul_prod_erase Finset.univ (fun i ↦ (w i).asIdeal) (Finset.mem_univ τ)]
    exact Ideal.mul_le_left
  have hx' : a - 1 = -x := by rw [← sum]; abel
  rw [hx']
  exact (w τ).asIdeal.neg_mem (h hx)

/-- A scalar in the conjugate wild ideal acts formally unramified on the actual
integral group over the valuation ring at the chosen split place. -/
theorem MarkedPrincipalCMStage.exists_unramifiedStarWildScalar
    {F : IntermediateField ℚ ℂ} [NumberField F] (G : MarkedPrincipalCMStage P s F)
    (dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G.principal.group.hom)
    (β : 𝓞 P.F) (split : SplitsCompletely (P.E s) p) :
    let host := G.principal.model G.parallelogram
    letI : ModuleObj (𝓞 (P.E s)) host.group := G.action
    let A := placeModel F.val.toRingHom host p
    letI : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback (A := host.group) (integralBase F.val.toRingHom p)
    ∃ a ∈ starIdeal (levelWildIdeal P s (p := p) β), FormallyUnramified (a • 𝟙 A).left := by
  let host := G.principal.model G.parallelogram
  let : ModuleObj (𝓞 (P.E s)) host.group := G.action
  let R := embValRing (p := p)
  let A := placeModel F.val.toRingHom host p
  let : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback (A := host.group) (integralBase F.val.toRingHom p)
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  have HA := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := host.group) (integralBase F.val.toRingHom p)
  have H := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) (complexBase F.val.toRingHom)
  obtain ⟨j, hj, _⟩ := IsGroupBaseChange.exists_factorThrough HA H
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := R) ≫ integralBase F.val.toRingHom p = complexBase F.val.toRingHom)
  let u := G.uniformisation
  have cm (a : 𝓞 (P.E s)) (v : P.Φ s × Unit → ℂ) : u.expMap (fun i ↦ Φ i.1 (a : P.E s) * v i) = a • u.expMap v := by
    apply H.pointEquiv.injective
    apply (cancel_epi (complexBaseIso F.val.toRingHom).hom).mp
    rw [H.pointEquiv.map_smul, ModuleObj.comp_smul]
    exact G.cm_marked a v
  have dimA : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback host.group.hom (integralBase F.val.toRingHom p)) dim
  obtain ⟨V, z, m, charts⟩ := New.exists_isLieChart (O := 𝓞 (P.E s)) dimA (𝟙 _)
  obtain ⟨a, ha, one⟩ := exists_unitMultiplier_starWildIdeal P s β split
  have unit : IsUnit (m a) := isUnit_tangent_of_congruence hj u cm
    (charts (φ := CommRingCat.ofHom (algebraMap R ℂ)) (Category.comp_id _)) one
  have chart : IsLieChart A (𝟙 _) V z m := by simpa using charts (φ := 𝟙 _) (by simp)
  exact ⟨a, ha, CMGoodReduction.formallyUnramified_of_unit_lieAction chart a unit⟩

/-- The conjugate wild ideal defines an étale isogeny of the actual marked
special fibre. Its kernel on arbitrary test schemes is precisely the ideal torsion. -/
theorem MarkedPrincipalCMStage.etaleStarWildQuotient
    {F : IntermediateField ℚ ℂ} [NumberField F] (G : MarkedPrincipalCMStage P s F)
    (dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G.principal.group.hom)
    (β : 𝓞 P.F) (split : SplitsCompletely (P.E s) p) :
    let host := G.principal.model G.parallelogram
    letI : ModuleObj (𝓞 (P.E s)) host.group := G.action
    let A₀ := specialFibre F.val.toRingHom host p
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase F.val.toRingHom p)
    let κ := IsLocalRing.ResidueField (embValRing (p := p))
    let J := starIdeal (levelWildIdeal P s (p := p) β)
    ∀ {Q : Over (Spec (.of κ))} [IsAbelianScheme Q] [_order : ModuleObj (𝓞 (P.E s)) Q] (q : A₀ ⟶ Q)
      [_linear : IsLinear (R := 𝓞 (P.E s)) q] [_isogeny : IsIsogeny q],
      (∀ {T : Over (Spec (.of κ))} (x : T ⟶ A₀), x ≫ q = 0 ↔ x ∈ Submodule.torsionBySet (𝓞 (P.E s)) (T ⟶ A₀) J) →
      Etale q.left ∧ Nat.card {x : 𝟙_ (Over (Spec (.of κ))) ⟶ A₀ // x ≫ q = 0} = J.absNorm ∧
      ∀ {D : Type} [Finite D] (z : D → (𝟙_ (Over (Spec (.of κ))) ⟶ A₀)),
        Function.Injective z → (∀ d, z d ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ J) → J.absNorm ≤ Nat.card D →
        (∀ d, z d ≫ q = 0) ∧ ∀ (L : Type) [Field L] (b : Spec (.of L) ⟶ Spec (.of κ))
          (x : Over.mk b ⟶ A₀), x ≫ q = 0 → ∃ d, x = CartesianMonoidalCategory.toUnit _ ≫ z d := by
  let host := G.principal.model G.parallelogram
  let : ModuleObj (𝓞 (P.E s)) host.group := G.action
  let R := embValRing (p := p)
  let κ := IsLocalRing.ResidueField R
  let A := placeModel F.val.toRingHom host p
  let A₀ := specialFibre F.val.toRingHom host p
  let : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback (A := host.group) (integralBase F.val.toRingHom p)
  let : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase F.val.toRingHom p)
  let J := starIdeal (levelWildIdeal P s (p := p) β)
  have ne : levelWildIdeal P s (p := p) β ≠ ⊥ := by
    apply Finset.prod_ne_zero_iff.mpr
    intro τ _
    exact (placeOfEmb (ιₚ.comp (Φ τ))).ne_bot
  dsimp only
  intro Q _ _ q _ _ ker
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  have HA := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := host.group) (integralBase F.val.toRingHom p)
  have H₀ := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := host.group) (residueBase F.val.toRingHom p)
  obtain ⟨π, hπ, _⟩ := IsGroupBaseChange.exists_factorThrough HA H₀
    (rfl : specMap (IsLocalRing.residue R) ≫ integralBase F.val.toRingHom p = residueBase F.val.toRingHom p)
  obtain ⟨a, ha, unram⟩ := G.exists_unramifiedStarWildScalar P s dim β split
  have : IsLocallyNoetherian Q.left := LocallyOfFiniteType.isLocallyNoetherian Q.hom
  have et : Etale q.left := CMGoodReduction.etale_idealIsogeny_of_unramifiedScalar q (fun x hx ↦ (ker x).mp hx) ha
    (CMGoodReduction.formallyUnramified_smul_baseChange hπ unram)
  obtain ⟨B, j, _, _, fin, flat, closed, _, rep, rank, _⟩ := G.exists_flatIdealKernel J (starIdeal_ne_bot ne)
  obtain ⟨C, i, hi, torsion, finite, length⟩ := rep.fibre_of_constantRank closed rank H₀
  have : Mono i := Over.mono_of_mono_left i
  have finiteKernel : IsFiniteKernelRing q C i := by
    refine ⟨finite, inferInstanceAs (Module.Flat κ C), hi,
      (ker i).mpr ((torsion i).mp ⟨𝟙 _, Category.id_comp _⟩), ?_⟩
    intro T x hx
    exact (torsion x).mpr ((ker x).mp hx)
  let : IsAlgClosed κ := ((IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ).of_surjective
    (IsLocalRing.residue_surjective (R := R))).isAlgClosed
  refine ⟨et, (New.WeakNeron.TorsionDegree.finiteKernel_card_eq finiteKernel).trans length, fun z inj mem card ↦ ?_⟩
  exact ⟨fun d ↦ (ker _).mpr (mem d), fun L _ b x kill ↦
    torsion.exhausts_geometricPoints z inj mem (length.le.trans card) L b x ((ker x).mp kill)⟩

/-- The global conjugate-ideal isogeny and its reverse specialize to the prescribed étale kernel
on the integral and residue fibres of the very same marked stage. -/
def MarkedPrincipalCMStage.HasIntegralEtaleWildQuotient {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F)
    (β : 𝓞 P.F) : Prop :=
    let R := 𝓞 F
    let host := G.principal.model G.parallelogram
    let κ := IsLocalRing.ResidueField (embValRing (p := p))
    let b := residueBase F.val.toRingHom p
    let A₀ := specialFibre F.val.toRingHom host p
    letI : ModuleObj (𝓞 (P.E s)) host.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) b
    let I := levelWildIdeal P s (p := p) β
    let J := starIdeal I
    ∃ (Y : Over (Spec (.of R))) (_ : IsAbelianScheme Y) (_ : ModuleObj (𝓞 (P.E s)) Y)
      (f : host.group ⟶ Y) (r : Y ⟶ host.group),
      IsLinear (R := 𝓞 (P.E s)) f ∧ IsLinear (R := 𝓞 (P.E s)) r ∧ IsIsogeny f ∧ IsIsogeny r ∧
      f ≫ r = J.absNorm • 𝟙 host.group ∧ r ≫ f = J.absNorm • 𝟙 Y ∧
      Etale ((Over.pullback (specMap (algebraMap (𝓞 F)
        ((placeOfEmb (ιₚ.comp F.val.toRingHom)).adicCompletionIntegers F)))).map f).left ∧
      Etale ((Over.pullback (integralBase F.val.toRingHom p)).map f).left ∧
      let q := (Over.pullback b).map f
      IsLinear (R := 𝓞 (P.E s)) q ∧ IsIsogeny q ∧ Etale q.left ∧
      Nat.card {x : 𝟙_ (Over (Spec (.of κ))) ⟶ A₀ // x ≫ q = 0} = (starIdeal I).absNorm ∧
      (∀ {T : Over (Spec (.of κ))} (x : T ⟶ A₀), x ≫ q = 0 ↔
        x ∈ Submodule.torsionBySet (𝓞 (P.E s)) (T ⟶ A₀) (starIdeal I)) ∧
      ∀ z : Additive (Multiplicative (𝓞 (P.E s) ⧸ I)) →+ (𝟙_ (Over (Spec (.of κ))) ⟶ A₀),
        Function.Injective z → (∀ d, z d ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ (starIdeal I)) →
        (∀ d, z d ≫ q = 0) ∧ ∀ (L : Type) [Field L] (b : Spec (.of L) ⟶ Spec (.of κ))
          (x : Over.mk b ⟶ A₀), x ≫ q = 0 → ∃ d, x = CartesianMonoidalCategory.toUnit _ ≫ z d

/-- Specializing the specified global ideal quotient keeps its kernel on every residue test
scheme. The integral isogeny is étale even when the residue characteristic divides its degree. -/
theorem MarkedPrincipalCMStage.splitIdealQuotient_specialization {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G.principal.group.hom)
    (β : 𝓞 P.F) (split : SplitsCompletely (P.E s) p)
    {Y : Over (Spec (.of (𝓞 F)))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    (f : G.principal.group ⟶ Y) (r : Y ⟶ G.principal.group)
    (full : G.IsIntegralIdealQuotient (starIdeal (levelWildIdeal P s (p := p) β)) f r) :
    let host := G.principal.model G.parallelogram
    let κ := IsLocalRing.ResidueField (embValRing (p := p))
    let b := residueBase F.val.toRingHom p
    let A₀ := specialFibre F.val.toRingHom host p
    letI : ModuleObj (𝓞 (P.E s)) host.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) b
    let I := levelWildIdeal P s (p := p) β
    Etale ((Over.pullback (integralBase F.val.toRingHom p)).map f).left ∧
    let q : A₀ ⟶ (Over.pullback b).obj Y := (Over.pullback b).map f
    IsLinear (R := 𝓞 (P.E s)) q ∧ IsIsogeny q ∧ Etale q.left ∧
    Nat.card {x : 𝟙_ (Over (Spec (.of κ))) ⟶ A₀ // x ≫ q = 0} = (starIdeal I).absNorm ∧
    (∀ {T : Over (Spec (.of κ))} (x : T ⟶ A₀), x ≫ q = 0 ↔
      x ∈ Submodule.torsionBySet (𝓞 (P.E s)) (T ⟶ A₀) (starIdeal I)) ∧
    ∀ z : Additive (Multiplicative (𝓞 (P.E s) ⧸ I)) →+ (𝟙_ (Over (Spec (.of κ))) ⟶ A₀),
      Function.Injective z → (∀ d, z d ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ (starIdeal I)) →
      (∀ d, z d ≫ q = 0) ∧ ∀ (L : Type) [Field L] (b : Spec (.of L) ⟶ Spec (.of κ))
        (x : Over.mk b ⟶ A₀), x ≫ q = 0 → ∃ d, x = CartesianMonoidalCategory.toUnit _ ≫ z d := by
  let I := levelWildIdeal P s (p := p) β
  have ne : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (placeOfEmb (ιₚ.comp (Φ τ))).ne_bot
  have : Finite (𝓞 (P.E s) ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot _ ne
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  obtain ⟨B, j, lf, _, isog, _, _, _, _, _, _, rep, test, _, _⟩ := full
  have ker {T : Over _} (x : T ⟶ G.principal.group) :
      x ≫ f = 0 ↔ x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ (starIdeal I) := (test x).trans (rep x)
  let v := integralBase F.val.toRingHom p
  let fv := (Over.pullback v).map f
  obtain ⟨lv, iv, kv⟩ := idealQuotient_pullback f ker v
  have : IsLinear (R := 𝓞 (P.E s)) fv := lv
  have : IsIsogeny fv := iv
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : LocallyOfFinitePresentation fv.left := MorphismProperty.overPullbackMap v f inferInstance
  obtain ⟨a, ha, unram⟩ := G.exists_unramifiedStarWildScalar P s dim β split
  have etv := CMGoodReduction.etale_idealIsogeny_of_unramifiedScalar fv (fun x hx ↦ (kv x).mp hx) ha unram
  let b := residueBase F.val.toRingHom p
  let q := (Over.pullback b).map f
  obtain ⟨lin, isog₀, ker₀⟩ := idealQuotient_pullback f ker b
  obtain ⟨et, card, exhaust⟩ := MarkedPrincipalCMStage.etaleStarWildQuotient P s
    G dim β split (Q := (Over.pullback b).obj Y)
    (_order := New.instModuleObjObjOverSchemePullback (A := Y) b) q (_linear := lin) (_isogeny := isog₀) ker₀
  refine ⟨etv, lin, isog₀, et, card, ker₀, fun z inj mem ↦ exhaust z inj mem ?_⟩
  change (starIdeal I).absNorm ≤ Nat.card (𝓞 (P.E s) ⧸ I)
  rw [absNorm_starIdeal, Ideal.absNorm_eq_natCard]

/-- At a completely split place the marked stage supplies the isogeny and the
scheme-theoretic conjugate-ideal kernel in its definition. -/
theorem MarkedPrincipalCMStage.integralEtaleWildQuotient {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G.principal.group.hom)
    (β : 𝓞 P.F) (split : SplitsCompletely (P.E s) p)
    (quotients : G.HasIntegralIdealQuotients := G.integralIdealQuotients) :
    G.HasIntegralEtaleWildQuotient P s (p := p) β := by
  let I := levelWildIdeal P s (p := p) β
  have ne : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (placeOfEmb (ιₚ.comp (Φ τ))).ne_bot
  obtain ⟨Y, ab, ord, f, r, full⟩ := quotients (starIdeal I) (starIdeal_ne_bot ne)
  have loc := G.splitIdealQuotient_specialization P s dim β split f r full
  obtain ⟨_, _, lf, lr, isog, rev, fr, rf, _⟩ := full
  exact ⟨Y, ab, ord, f, r, lf, lr, isog, rev, fr, rf, etale_completed_of_embedded f loc.1, loc⟩

/-- The special fibre of the integral isogeny carries the same kernel on every test scheme. -/
theorem MarkedPrincipalCMStage.etaleWildQuotient {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F)
    (dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G.principal.group.hom) (β : 𝓞 P.F) (split : SplitsCompletely (P.E s) p) :
    let host := G.principal.model G.parallelogram
    let κ := IsLocalRing.ResidueField (embValRing (p := p))
    let A₀ := specialFibre F.val.toRingHom host p
    letI : ModuleObj (𝓞 (P.E s)) host.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := host.group) (residueBase F.val.toRingHom p)
    let I := levelWildIdeal P s (p := p) β
    ∃ (Q : Over (Spec (.of κ))) (_ : IsAbelianScheme Q) (_ : ModuleObj (𝓞 (P.E s)) Q) (q : A₀ ⟶ Q),
      IsLinear (R := 𝓞 (P.E s)) q ∧ IsIsogeny q ∧ Etale q.left ∧
      Nat.card {x : 𝟙_ (Over (Spec (.of κ))) ⟶ A₀ // x ≫ q = 0} = (starIdeal I).absNorm ∧
      (∀ {T : Over (Spec (.of κ))} (x : T ⟶ A₀), x ≫ q = 0 ↔
        x ∈ Submodule.torsionBySet (𝓞 (P.E s)) (T ⟶ A₀) (starIdeal I)) ∧
      ∀ z : Additive (Multiplicative (𝓞 (P.E s) ⧸ I)) →+ (𝟙_ (Over (Spec (.of κ))) ⟶ A₀),
        Function.Injective z → (∀ d, z d ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ (starIdeal I)) →
        (∀ d, z d ≫ q = 0) ∧ ∀ (L : Type) [Field L] (b : Spec (.of L) ⟶ Spec (.of κ))
          (x : Over.mk b ⟶ A₀), x ≫ q = 0 → ∃ d, x = CartesianMonoidalCategory.toUnit _ ≫ z d := by
  obtain ⟨Y, _, _, f, _, _, _, _, _, _, _, _, _, lin, isog, et, card, ker, exhaust⟩ :=
    G.integralEtaleWildQuotient P s dim β split
  let b := residueBase F.val.toRingHom p
  exact ⟨(Over.pullback b).obj Y, inferInstance, inferInstance, (Over.pullback b).map f, lin, isog, et, card, ker, exhaust⟩

end ERH.VacuumDescent.CubicalFibreModel
