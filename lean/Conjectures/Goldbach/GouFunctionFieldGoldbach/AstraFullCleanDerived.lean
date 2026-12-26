import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Kunneth.Limits.PushforwardLimit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Kunneth.Limits.DimensionShift
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeDescentLimit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Kunneth.Limits.PushforwardZeroDescent
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Kunneth.Limits.StageAlgebra
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Kunneth.Limits.VaryingBase
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeFixed
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Kunneth.LimitBaseChange
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOpenLocal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Kunneth.Limits.Transport
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.HasLimits
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSeparable
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraUniv
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Algebra
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.EtaleLimitDescent
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeProOpen
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGenericPt
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.Monoidal
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperJac
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.RingTheory.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBCPlus
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.BaseChange.DerivedComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.BaseChange.DerivedUnboundedPlus

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgePushforwardLimit
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeVaryingBase
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeLimitSquares
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeLimitQC
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeLimitOpen
section
section



universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor AlgebraicGeometry.Etale

namespace AlgebraicGeometry

private theorem gouBridgeLimitMapFst {S T : Scheme.{u}} (g : T ⟶ S)
    {I : Type u} [Category.{u} I] (X : I ⥤ Scheme.{u})
    (p : X ⟶ (Functor.const I).obj S) {i j : I} (φ : i ⟶ j) :
    (Etale.smoothLimitPullbackFunctor g X p).map φ ≫ pullback.fst g (p.app j) =
      pullback.fst g (p.app i) ≫ 𝟙 T := by
  have hp : X.map φ ≫ p.app j = p.app i := by simpa using p.naturality φ
  have hw : (pullback.fst g (p.app i) ≫ 𝟙 T) ≫ g =
      (pullback.snd g (p.app i) ≫ X.map φ) ≫ p.app j :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun q => pullback.fst g (p.app i) ≫ q) (Category.id_comp g)).trans
        ((pullback.condition (f := g) (g := p.app i)).trans
          ((congrArg (fun q => pullback.snd g (p.app i) ≫ q) hp.symm).trans
            (Category.assoc _ _ _).symm)))
  exact pullback.lift_fst (pullback.fst g (p.app i) ≫ 𝟙 T)
    (pullback.snd g (p.app i) ≫ X.map φ) hw

private theorem gouBridgeLimitConeNaturality {S T Y : Scheme.{u}} (g : T ⟶ S)
    {I : Type u} [Category.{u} I] (X : I ⥤ Scheme.{u})
    (p : X ⟶ (Functor.const I).obj S) (cX : Cone X) (e : Y ⟶ T) (h : Y ⟶ cX.pt)
    (m : ∀ i, Y ⟶ pullback g (p.app i))
    (hf : ∀ i, m i ≫ pullback.fst g (p.app i) = e)
    (hs : ∀ i, m i ≫ pullback.snd g (p.app i) = h ≫ cX.π.app i)
    {i j : I} (φ : i ⟶ j) :
    𝟙 Y ≫ m j = m i ≫ (Etale.smoothLimitPullbackFunctor g X p).map φ := by
  apply pullback.hom_ext
  · calc
      (𝟙 Y ≫ m j) ≫ pullback.fst g (p.app j) = e :=
        (congrArg (fun k => k ≫ pullback.fst g (p.app j)) (Category.id_comp (m j))).trans (hf j)
      _ = (m i ≫ (Etale.smoothLimitPullbackFunctor g X p).map φ) ≫ pullback.fst g (p.app j) := by
        symm
        calc
          _ = m i ≫ ((Etale.smoothLimitPullbackFunctor g X p).map φ ≫
                pullback.fst g (p.app j)) := Category.assoc _ _ _
          _ = m i ≫ pullback.fst g (p.app i) ≫ 𝟙 T :=
            congrArg (fun q => m i ≫ q) (gouBridgeLimitMapFst g X p φ)
          _ = (m i ≫ pullback.fst g (p.app i)) ≫ 𝟙 T := (Category.assoc _ _ _).symm
          _ = e ≫ 𝟙 T := congrArg (fun q => q ≫ 𝟙 T) (hf i)
          _ = e := Category.comp_id e
  · calc
      (𝟙 Y ≫ m j) ≫ pullback.snd g (p.app j) = h ≫ cX.π.app j :=
        (congrArg (fun k => k ≫ pullback.snd g (p.app j)) (Category.id_comp (m j))).trans (hs j)
      _ = (m i ≫ (Etale.smoothLimitPullbackFunctor g X p).map φ) ≫ pullback.snd g (p.app j) := by
        symm
        calc
          _ = m i ≫ ((Etale.smoothLimitPullbackFunctor g X p).map φ ≫
                pullback.snd g (p.app j)) := Category.assoc _ _ _
          _ = m i ≫ pullback.snd g (p.app i) ≫ X.map φ :=
            congrArg (fun q => m i ≫ q) (Etale.isPullback_smoothLimitPullbackFunctor_map g X p φ).w
          _ = (m i ≫ pullback.snd g (p.app i)) ≫ X.map φ := (Category.assoc _ _ _).symm
          _ = (h ≫ cX.π.app i) ≫ X.map φ := congrArg (fun q => q ≫ X.map φ) (hs i)
          _ = h ≫ cX.π.app i ≫ X.map φ := Category.assoc _ _ _
          _ = h ≫ cX.π.app j := congrArg (fun q => h ≫ q) (cX.w φ)

variable (Λ : Type (u + 1)) [CommRing Λ]
section AstraLocalQC

variable {S T : Scheme.{u}} (g : T ⟶ S) {I : Type u} [Category.{u} I] (X : I ⥤ Scheme.{u})
  (p : X ⟶ (Functor.const I).obj S)

variable [∀ i, QuasiCompact (p.app i)] [∀ i, QuasiSeparated (p.app i)]
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (X.map f)]

private theorem astraLocalBaseChangeEtaleLimitQC [IsCofiltered I]
    [QuasiCompact g] [QuasiSeparated g] [CompactSpace S] [QuasiSeparatedSpace S]
    [∀ i, Etale (p.app i)] {cX : Cone X} (hX : IsLimit cX) (p₀ : cX.pt ⟶ S)
    (hp₀ : ∀ i, cX.π.app i ≫ p.app i = p₀) {Y : Scheme.{u}} {e : Y ⟶ T} {h : Y ⟶ cX.pt}
    (sq : IsPullback e h g p₀) (q : ℤ) (F : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    :
    IsIso (Etale.baseChangeHomologyMap Λ sq q F) := by
  have : IsConnected I := IsCofiltered.isConnected I
  have : ∀ i, CompactSpace (((Functor.const I).obj S).obj i) := fun _ ↦
    inferInstanceAs (CompactSpace S)
  have : ∀ i, QuasiSeparatedSpace (((Functor.const I).obj S).obj i) :=
    fun _ ↦ inferInstanceAs (QuasiSeparatedSpace S)
  have : ∀ i, CompactSpace (X.obj i) := fun i ↦ QuasiCompact.compactSpace_of_compactSpace (p.app i)
  have : ∀ i, QuasiSeparatedSpace (X.obj i) := fun i ↦ quasiSeparatedSpace_of_quasiSeparated
    (p.app i)
  have : ∀ i, QuasiCompact (((Functor.const I).map g).app i) := fun _ ↦
    inferInstanceAs (QuasiCompact g)
  have : ∀ i, QuasiSeparated (((Functor.const I).map g).app i) := fun _ ↦
    inferInstanceAs (QuasiSeparated g)
  have : ∀ {i j : I} (f : i ⟶ j), IsAffineHom (((Functor.const I).obj S).map f) :=
    fun _ ↦ (inferInstance : IsAffineHom (𝟙 S))
  have : ∀ {i j : I} (f : i ⟶ j), IsAffineHom (((Functor.const I).obj T).map f) :=
    fun _ ↦ (inferInstance : IsAffineHom (𝟙 T))
  let e' : Etale.smoothLimitPullbackFunctor g X p ⟶ (Functor.const I).obj T :=
    { app i := pullback.fst g (p.app i)
      naturality i j f := gouBridgeLimitMapFst g X p f }
  let h' : Etale.smoothLimitPullbackFunctor g X p ⟶ X :=
    { app i := pullback.snd g (p.app i)
      naturality i j f := (Etale.isPullback_smoothLimitPullbackFunctor_map g X p f).w }
  have hsq (i : I) : IsPullback (e'.app i) (h'.app i) (((Functor.const I).map g).app i)
      (p.app i) := IsPullback.of_hasPullback g (p.app i)
  have hcomm (i : I) : e ≫ g = (h ≫ cX.π.app i) ≫ p.app i := by
    rw [sq.w, Category.assoc, hp₀]
  let mY (i : I) := pullback.lift e (h ≫ cX.π.app i) (hcomm i)
  have hfY (i : I) : mY i ≫ pullback.fst g (p.app i) = e :=
    pullback.lift_fst e (h ≫ cX.π.app i) (hcomm i)
  have hsY (i : I) : mY i ≫ pullback.snd g (p.app i) = h ≫ cX.π.app i :=
    pullback.lift_snd e (h ≫ cX.π.app i) (hcomm i)
  let cY : Cone (Etale.smoothLimitPullbackFunctor g X p) :=
    { pt := Y
      π :=
        { app := mY
          naturality i j f := gouBridgeLimitConeNaturality g X p cX e h mY hfY hsY f } }
  have hcY : IsLimit cY := isLimitOfIsPullbackOfIsConnected h' cY cX
    { hom := h
      w i := (hsY i).symm }
    (fun i ↦ by
      refine IsPullback.of_right ?_ (hsY i) (IsPullback.of_hasPullback g (p.app i))
      change IsPullback (mY i ≫ pullback.fst g (p.app i)) h g (cX.π.app i ≫ p.app i)
      rw [hfY i, hp₀ i]
      exact sq)
    hX
  have key := Etale.isIso_baseChangeHomologyMap_of_isLimit Λ p ((Functor.const I).map g) e' h'
    hsq (isLimitConstCone I S) hX (isLimitConstCone I T) hcY (p₀ := p₀) (g₀ := g) (e₀ := e)
    (h₀ := h) (fun i ↦ (Category.comp_id _).trans (hp₀ i).symm)
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun i ↦ (Category.comp_id _).trans (hfY i).symm)
    (fun i ↦ (hsY i).symm) sq (𝟙 _) (𝟙 T) (fun _ ↦ Category.id_comp _) F q (fun i ↦ ?_)
  · exact (Etale.isIso_baseChangeHomologyMap_iff_of_iso Λ sq q
      ((Etale.upperStarId (ModuleCat.{u + 1} Λ) T).app F)).1 key
  · refine (Etale.isIso_baseChangeHomologyMap_iff_of_iso Λ (hsq i) q
      ((Etale.upperStarId (ModuleCat.{u + 1} Λ) T).app F)).2 ?_
    rw [Etale.isIso_baseChangeHomologyMap_iff, Etale.baseChange_eq_derivedBaseChangeMapPlus]
    have := Etale.isIso_derivedBaseChangeMapPlus_of_etale Λ (hsq i)
    infer_instance



end AstraLocalQC

theorem Etale.isIso_baseChangeHomologyMap_of_isLimit_etale' {S T : Scheme.{u}} (g : T ⟶ S)
    [QuasiCompact g] [QuasiSeparated g] {I : Type u} [Category.{u} I] [IsCofiltered I]
    (X : I ⥤ Scheme.{u}) (p : X ⟶ (Functor.const I).obj S) [∀ i, Etale (p.app i)]
    [∀ i, QuasiCompact (p.app i)] [∀ i, QuasiSeparated (p.app i)]
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (X.map f)] {cX : Cone X} (hX : IsLimit cX)
    (p₀ : cX.pt ⟶ S) (hp₀ : ∀ i, cX.π.app i ≫ p.app i = p₀) {Y : Scheme.{u}} {e : Y ⟶ T}
    {h : Y ⟶ cX.pt} (sq : IsPullback e h g p₀) (q : ℤ)
    (F : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    :
    IsIso (Etale.baseChangeHomologyMap Λ sq q F) := by
  have : IsConnected I := IsCofiltered.isConnected I

  let a (V : S.affineOpens) := pullback.fst p₀ V.1.ι
  let f (V : S.affineOpens) := pullback.snd p₀ V.1.ι
  let b (V : S.affineOpens) := V.1.ι
  let c' (V : S.affineOpens) := pullback.fst g V.1.ι
  let g' (V : S.affineOpens) := pullback.snd g V.1.ι
  let e' (V : S.affineOpens) := pullback.fst (g' V) (f V)
  let h' (V : S.affineOpens) := pullback.snd (g' V) (f V)
  refine Etale.isIso_baseChangeHomologyMap_of_etale_cover Λ a (fun x ↦ ?_) f b
    (fun V ↦ pullback.condition.symm) c' g' (fun V ↦ IsPullback.of_hasPullback g V.1.ι) e' h'
    (fun V ↦ IsPullback.of_hasPullback (g' V) (f V)) sq q F (fun V ↦ ?_)
  · obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (p₀.base x)) isOpen_univ
    obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p₀)
      (g := Scheme.Opens.ι V) x (⟨p₀.base x, hxV⟩ : (V : Scheme.{u})) rfl
    exact ⟨⟨V, hV⟩, y, hy⟩
  ·                                                  
    have : QuasiCompact (g' V) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback g V.1.ι) inferInstance
    have : QuasiSeparated (g' V) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback g V.1.ι) inferInstance
    let Xr := Etale.smoothLimitPullbackFunctor V.1.ι X p
    let pr : Xr ⟶ (Functor.const I).obj V.1 :=
      { app i := pullback.fst V.1.ι (p.app i)
        naturality i j φ := gouBridgeLimitMapFst V.1.ι X p φ }
    let sr : Xr ⟶ X :=
      { app i := pullback.snd V.1.ι (p.app i)
        naturality i j φ := (Etale.isPullback_smoothLimitPullbackFunctor_map V.1.ι X p φ).w }
    have : ∀ i, Etale (pr.app i) := fun i ↦
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback V.1.ι (p.app i)).flip inferInstance
    have : ∀ i, QuasiCompact (pr.app i) := fun i ↦
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback V.1.ι (p.app i)).flip inferInstance
    have : ∀ i, QuasiSeparated (pr.app i) := fun i ↦
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback V.1.ι (p.app i)).flip inferInstance
    have : ∀ {i j : I} (φ : i ⟶ j), IsAffineHom (Xr.map φ) := fun φ ↦
      (inferInstance : IsAffineHom ((Etale.smoothLimitPullbackFunctor V.1.ι X p).map φ))
    have hcomm (i : I) : f V ≫ V.1.ι = (a V ≫ cX.π.app i) ≫ p.app i := by
      rw [Category.assoc, hp₀, ← pullback.condition]
    let mr (i : I) := pullback.lift (f V) (a V ≫ cX.π.app i) (hcomm i)
    have hfr (i : I) : mr i ≫ pullback.fst V.1.ι (p.app i) = f V :=
      pullback.lift_fst (f V) (a V ≫ cX.π.app i) (hcomm i)
    have hsr (i : I) : mr i ≫ pullback.snd V.1.ι (p.app i) = a V ≫ cX.π.app i :=
      pullback.lift_snd (f V) (a V ≫ cX.π.app i) (hcomm i)
    let cr : Cone Xr :=
      { pt := pullback p₀ V.1.ι
        π :=
          { app := mr
            naturality i j φ :=
              gouBridgeLimitConeNaturality V.1.ι X p cX (f V) (a V) mr hfr hsr φ } }
    have hcr : IsLimit cr := isLimitOfIsPullbackOfIsConnected (I := I) sr cr cX
      { hom := a V
        w i := (hsr i).symm }
      (fun i ↦ by
        refine IsPullback.of_right ?_ (hsr i)
          (IsPullback.of_hasPullback V.1.ι (p.app i))
        change IsPullback (mr i ≫ pullback.fst V.1.ι (p.app i)) (a V) V.1.ι
          (cX.π.app i ≫ p.app i)
        rw [hfr i, hp₀ i]
        exact (IsPullback.of_hasPullback p₀ V.1.ι).flip)
      hX
    exact astraLocalBaseChangeEtaleLimitQC Λ (g' V) Xr pr hcr (f V)
      (fun i ↦ hfr i) (IsPullback.of_hasPullback (g' V) (f V)) q _


end AlgebraicGeometry



end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeFieldSep
section
section



universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor AlgebraicGeometry.Etale

namespace AlgebraicGeometry

variable (Λ : Type (u + 1)) [CommRing Λ]
theorem Etale.isIso_baseChangeHomologyMap_of_algSeparable {K L : Type u} [Field K]
    [Field L] [Algebra K L] [Algebra.IsSeparable K L] {S T S' T' : Scheme.{u}}
    (σ : S ⟶ Spec (.of K)) (g : T ⟶ S) [QuasiCompact g] [QuasiSeparated g] (p : S' ⟶ S)
    (σ' : S' ⟶ Spec (.of L))
    (hS : IsPullback p σ' σ (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    {e : T' ⟶ T} {h : T' ⟶ S'} (sq : IsPullback e h g p) (q : ℤ)
    (F : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    :
    IsIso (Etale.baseChangeHomologyMap Λ sq q F) := by
  let 𝒜 := {A : Subalgebra K L // Algebra.Etale K A ∧ A.FG}
  obtain ⟨hne, hdir, -, -, ⟨hD₀⟩, -, -⟩ :=
    FieldTheory.separable_extension_is_filtered_colimit_etale (K := K) (L := L)
  have : IsDirected 𝒜 (· ≤ ·) := ⟨hdir⟩
  have : IsFiltered 𝒜 := isFiltered_of_directed_le_nonempty 𝒜
  let D₀ : 𝒜ᵒᵖ ⥤ Scheme.{u} :=
    (FieldTheory.etaleSubalgebraDiagram K L).op ⋙ Scheme.Spec
  let π : D₀ ⟶ (Functor.const 𝒜ᵒᵖ).obj (Spec (.of K)) :=
    { app A := Spec.map (CommRingCat.ofHom (algebraMap K A.unop.1))
      naturality A B f := by
        simp only [D₀, Functor.comp_obj, Functor.op_obj, Functor.comp_map, Functor.op_map,
          Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        erw [Scheme.Spec_map, ← Spec.map_comp] <;> rfl }
  have hP (A : 𝒜ᵒᵖ) :
      (Scheme.Spec.mapCone (FieldTheory.etaleSubalgebraCocone K L).op).π.app A ≫ π.app A =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    simp only [Functor.mapCone_π_app, Cocone.op_π, NatTrans.op_app, Scheme.Spec_map, π]
    erw [← Spec.map_comp] <;> rfl
  let X := baseChangeOverDiagram D₀ π σ
  let c := baseChangeOverCone D₀ π
    (Scheme.Spec.mapCone (FieldTheory.etaleSubalgebraCocone K L).op)
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) (fun A ↦ (hP A).symm) σ
  have hc : IsLimit c := isLimitBaseChangeOverCone D₀ π _ _ (fun A ↦ (hP A).symm) σ hD₀
  let c' := c.extend hS.isoPullback.hom
  have hc' : IsLimit c' := hc.ofIsoLimit (Cone.extendIso c hS.isoPullback.symm)
  let pX : X ⟶ (Functor.const 𝒜ᵒᵖ).obj S :=
    { app A := pullback.fst σ (π.app A)
      naturality A B f := by
        simp [X]
        have hπ : D₀.map f ≫ π.app B = π.app A := by simpa using π.naturality f
        have hw : (pullback.fst σ (π.app A) ≫ 𝟙 S) ≫ σ =
            (pullback.snd σ (π.app A) ≫ D₀.map f) ≫ π.app B :=
          (Category.assoc _ _ _).trans
            ((congrArg (fun k => pullback.fst σ (π.app A) ≫ k) (Category.id_comp σ)).trans
              ((pullback.condition (f := σ) (g := π.app A)).trans
                ((congrArg (fun k => pullback.snd σ (π.app A) ≫ k) hπ.symm).trans
                  (Category.assoc _ _ _).symm)))
        exact pullback.lift_fst (pullback.fst σ (π.app A) ≫ 𝟙 S)
          (pullback.snd σ (π.app A) ≫ D₀.map f) hw }
  have : ∀ A, Etale (π.app A) := fun A ↦ by
    have : Algebra.Etale K A.unop.1 := A.unop.2.1
    exact (HasRingHomProperty.Spec_iff (P := @Etale)
      (φ := CommRingCat.ofHom (algebraMap K A.unop.1))).2
      ((RingHom.etale_algebraMap (R := K) (S := A.unop.1)).2 this)
  have : ∀ A, QuasiCompact (π.app A) := fun A ↦
    (inferInstance : QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap K A.unop.1))))
  have : ∀ A, QuasiSeparated (π.app A) := fun A ↦
    (inferInstance : QuasiSeparated (Spec.map (CommRingCat.ofHom (algebraMap K A.unop.1))))
  have : ∀ A, Etale (pX.app A) := fun A ↦
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback σ (π.app A)).flip inferInstance
  have : ∀ A, QuasiCompact (pX.app A) := fun A ↦
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback σ (π.app A)).flip inferInstance
  have : ∀ A, QuasiSeparated (pX.app A) := fun A ↦
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback σ (π.app A)).flip inferInstance
  have : ∀ {A B : 𝒜ᵒᵖ} (f : A ⟶ B), IsAffineHom (D₀.map f) := fun f ↦
    (inferInstance : IsAffineHom (Spec.map _))
  exact Etale.isIso_baseChangeHomologyMap_of_isLimit_etale' Λ g X pX hc' p
    (fun A ↦ by
      let P := Spec.map (CommRingCat.ofHom (algebraMap K L))
      let v := (Scheme.Spec.mapCone (FieldTheory.etaleSubalgebraCocone K L).op).π.app A
      have hv : v ≫ π.app A = P := hP A
      have hw : (pullback.fst σ P ≫ 𝟙 S) ≫ σ =
          (pullback.snd σ P ≫ v) ≫ π.app A :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun k => pullback.fst σ P ≫ k) (Category.id_comp σ)).trans
            ((pullback.condition (f := σ) (g := P)).trans
              ((congrArg (fun k => pullback.snd σ P ≫ k) hv.symm).trans
                (Category.assoc _ _ _).symm)))
      change (hS.isoPullback.hom ≫
          pullback.lift (pullback.fst σ P ≫ 𝟙 S) (pullback.snd σ P ≫ v) hw) ≫
        pullback.fst σ (π.app A) = p
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun k => hS.isoPullback.hom ≫ k)
          (pullback.lift_fst (pullback.fst σ P ≫ 𝟙 S) (pullback.snd σ P ≫ v) hw)).trans
          ((congrArg (fun k => hS.isoPullback.hom ≫ k) (Category.comp_id _)).trans
            hS.isoPullback_hom_fst))) sq q F


end AlgebraicGeometry



end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeFieldAlgebraic
section
section
universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor AlgebraicGeometry.Etale

namespace AlgebraicGeometry

variable (Λ : Type (u + 1)) [CommRing Λ]
theorem Etale.isIso_baseChangeHomologyMap_of_algebraicExtension {K L : Type u} [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] {S T S' T' : Scheme.{u}} (σ : S ⟶ Spec (.of K)) (g : T ⟶ S)
    [QuasiCompact g] [QuasiSeparated g] (p : S' ⟶ S) (σ' : S' ⟶ Spec (.of L))
    (hS : IsPullback p σ' σ (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    {e : T' ⟶ T} {h : T' ⟶ S'} (sq : IsPullback e h g p) (q : ℤ)
    (F : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    :
    IsIso (Etale.baseChangeHomologyMap Λ sq q F) := by
  let M := separableClosure K L
  let ι := Spec.map (CommRingCat.ofHom (algebraMap K M))
  let j := Spec.map (CommRingCat.ofHom (algebraMap M L))
  have hj : IsUniversalHomeomorphism j :=
    Algebra.IsUniversalHomeomorphism.isUniversalHomeomorphism
  have hjι : j ≫ ι = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [← Spec.map_comp]
    rfl
  let p₁ := pullback.fst σ ι
  let σ₁ := pullback.snd σ ι
  let p₂ := pullback.lift p (σ' ≫ j) (by rw [hS.w,Category.assoc,hjι])
  have hp : p₂ ≫ p₁ = p := pullback.lift_fst _ _ _
  have sq₀ : IsPullback p₂ σ' σ₁ j := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback σ ι)
    rw [hp,hjι]
    exact hS
  have hp₂ : IsUniversalHomeomorphism p₂ := MorphismProperty.of_isPullback sq₀.flip inferInstance
  let e₁ := pullback.fst g p₁
  let g₁ := pullback.snd g p₁
  have sq₁ : IsPullback e₁ g₁ g p₁ := IsPullback.of_hasPullback g p₁
  let e₂ : T' ⟶ pullback g p₁ := pullback.lift e (h ≫ p₂) (by rw [sq.w,Category.assoc,hp])
  have he : e₂ ≫ e₁ = e := pullback.lift_fst _ _ _
  have sq₂ : IsPullback e₂ h g₁ p₂ := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) sq₁
    rw [he,hp]
    exact sq
  refine Etale.isIso_baseChangeHomologyMap_of_paste_horiz Λ sq₁ sq₂ sq he hp q F ?_ ?_
  · exact Etale.isIso_baseChangeHomologyMap_of_algSeparable Λ σ g p₁ σ₁
      (IsPullback.of_hasPullback σ ι) sq₁ q F
  · rw [Etale.isIso_baseChangeHomologyMap_iff, Etale.baseChange_eq_derivedBaseChangeMapPlus]
    have := Etale.isIso_derivedBaseChangeMapPlus_of_isUniversalHomeomorphism (ModuleCat.{u+1} Λ) sq₂
    infer_instance

end AlgebraicGeometry



end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeGenericCore
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraClean
noncomputable section


variable (Λ : Type 1) [CommRing Λ]
variable {X Z S T Y : Scheme.{0}} {k I : Type} [Field k]

set_option maxHeartbeats 1500000 in
theorem proOpen_map {p : Z ⟶ S} (h : ProOpen p)
    (g : T ⟶ S) [QuasiCompact g] [QuasiSeparated g]
    {b : Y ⟶ T} {j : Y ⟶ Z} (sq : IsPullback b j g p)
    (q : ℤ) (G : Sheaf T.smallEtaleTopology (ModuleCat.{1} Λ)) :
    IsIso (Etale.baseChangeHomologyMap Λ sq q G) := by
  obtain ⟨I,cat,hc,D,π,c,e,⟨hl⟩,hp,ho,hq,hf⟩ := h
  let z := c.extend e.hom
  have hz : IsLimit z := hl.ofIsoLimit (Cone.extendIso c e.symm)
  exact Etale.isIso_baseChangeHomologyMap_of_isLimit_etale' Λ g D π hz p
    (fun i => by simpa [z] using hp i) sq q G

set_option maxHeartbeats 1500000 in
theorem genericPoint_map [Fintype I] {p : Z ⟶ S} {e : Z ⟶ Spec (.of (Ω k I))}
    {σ : S ⟶ Spec (.of (Param k I))}
    (sq : IsPullback p e σ (Spec.map (CommRingCat.ofHom (γ k I))))
    (g : T ⟶ S) [QuasiCompact g] [QuasiSeparated g]
    {b : Y ⟶ T} {j : Y ⟶ Z} (t : IsPullback b j g p)
    (q : ℤ) (G : Sheaf T.smallEtaleTopology (ModuleCat.{1} Λ)) :
    IsIso (Etale.baseChangeHomologyMap Λ t q G) := by
  let u := Spec.map (CommRingCat.ofHom (τ k I))
  have h₀ : ProOpen u := by
    dsimp only [u]
    rw [τ_spec k I]
    exact stalkOpen _
  have he : Spec.map (CommRingCat.ofHom (γ k I)) =
      Spec.map (CommRingCat.ofHom (algebraMap (F k I) (Ω k I))) ≫ u := Spec.map_comp _ _
  rw [he] at sq
  have a := IsPullback.of_hasPullback σ u
  have a' := sq.of_right' a
  let p₀ := pullback.fst σ u
  let i := a.lift p (e ≫ Spec.map (CommRingCat.ofHom (algebraMap (F k I) (Ω k I)))) (by rw [Category.assoc]; exact sq.w)
  have hi : i ≫ p₀ = p := a.lift_fst .. 
  have d := IsPullback.of_hasPullback g p₀
  have t₀ : IsPullback b j g (i ≫ p₀) := by rw [hi]; exact t
  have d' := t₀.of_right' d
  refine Etale.isIso_baseChangeHomologyMap_of_paste_horiz Λ d d' t (d.lift_fst ..) hi q G
    (proOpen_map Λ (pullOpen h₀ a) g d q G) ?_
  exact Etale.isIso_baseChangeHomologyMap_of_algebraicExtension Λ
    (pullback.snd σ u) (pullback.snd g p₀) i e a' d' q _


end
end AstraClean

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeGenericDerived
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraClean
noncomputable section

variable (Λ : Type 1) [CommRing Λ]
variable {Z S T Y : Scheme.{0}} {k I : Type} [Field k]



theorem genericPoint_derived [Fintype I] {p : Z ⟶ S} {e : Z ⟶ Spec (.of (Ω k I))}
    {σ : S ⟶ Spec (.of (Param k I))}
    (sq : IsPullback p e σ (Spec.map (CommRingCat.ofHom (γ k I))))
    (g : T ⟶ S) [QuasiCompact g] [QuasiSeparated g]
    {b : Y ⟶ T} {j : Y ⟶ Z} (t : IsPullback b j g p)
    (G : Sheaf T.smallEtaleTopology (ModuleCat.{1} Λ)) :
    IsIso ((Etale.baseChange (ModuleCat.{1} Λ) t.toCommSq).app
      ((DerivedCategory.Plus.singleFunctor _ 0).obj G)) :=
  (DerivedCategory.Plus.isIso_iff _).mpr fun q =>
    (Etale.isIso_baseChangeHomologyMap_iff Λ t q G).mp (genericPoint_map Λ sq g t q G)


end
end AstraClean

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeGenericStable
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
namespace AstraClean
noncomputable section




variable {X Z S T Y₂ Y : Scheme.{0}} {g : T ⟶ S} {p₂ : Z ⟶ S} {e₂ : Y₂ ⟶ T} {h₂ : Y₂ ⟶ Z}
    {p₁ : X ⟶ Z} {e₁ : Y ⟶ Y₂} {h₁ : Y ⟶ X}
set_option maxHeartbeats 1800000 in
abbrev ptUnit (T : Scheme.{0}) := (DerivedCategory.Plus.singleFunctor (Sheaf T.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))) 0).obj (𝟙_ _)
set_option maxHeartbeats 1800000 in
abbrev BC (sq : IsPullback e₂ h₂ g p₂) : Prop :=
  IsIso ((Etale.baseChange (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq).app (ptUnit T))
set_option maxHeartbeats 1800000 in
def Universal (g : T ⟶ S) (p : Z ⟶ S) : Prop :=
  ∀ {Y : Scheme} {e : Y ⟶ T} {h : Y ⟶ Z} (sq : IsPullback e h g p), BC sq
set_option maxHeartbeats 1800000 in
def Stable (p : Z ⟶ S) : Prop :=
  ∀ {T : Scheme} (g : T ⟶ S) [IsOpenImmersion g] [QuasiCompact g], Universal g p
variable {k I : Type} [Field k]
set_option maxHeartbeats 1800000 in
theorem genericStable [Fintype I] {p : Z ⟶ S} {e : Z ⟶ Spec (.of (Ω k I))}
    {σ : S ⟶ Spec (.of (Param k I))}
    (sq : IsPullback p e σ (Spec.map (CommRingCat.ofHom (γ k I)))) (_hn : (2:k) ≠ 0) : Stable p := by
  intro T g _ _ Y b j t
  exact genericPoint_derived (AstraPower.R 0) sq g t (𝟙_ _)

end
end AstraClean

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeCleanPaste
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
namespace AstraClean
noncomputable section




variable {X Z S T Y₂ Y : Scheme.{0}} {g : T ⟶ S} {p₂ : Z ⟶ S} {e₂ : Y₂ ⟶ T} {h₂ : Y₂ ⟶ Z}
    {p₁ : X ⟶ Z} {e₁ : Y ⟶ Y₂} {h₁ : Y ⟶ X}
set_option maxHeartbeats 1800000 in
def upperUnit (e : Y₂ ⟶ T) : ((e)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategoryPlus.obj (ptUnit T) ≅ ptUnit Y₂ :=
  (((e)^*[(ModuleCat.{1} (AstraPower.R 0))]).mapDerivedCategoryPlusSingleFunctor 0).app (𝟙_ _) ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso (Functor.Monoidal.εIso (e)^*[(ModuleCat.{1} (AstraPower.R 0))]).symm
set_option maxHeartbeats 1800000 in
theorem cancelBC {e : Y ⟶ T} {p : X ⟶ S}
    (sq₂ : IsPullback e₂ h₂ g p₂) (sq₁ : IsPullback e₁ h₁ h₂ p₁)
    (sq : IsPullback e h₁ g p) (he : e₁ ≫ e₂ = e) (hp : p₁ ≫ p₂ = p)
    (hs₂ : BC sq₂) : BC sq ↔ BC sq₁ := by
  subst e p
  unfold BC at *
  rw [Etale.baseChange_app_paste_horiz (AstraPower.R 0) sq₂.toCommSq sq₁.toCommSq sq.toCommSq (ptUnit T),
    isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff]
  exact NatTrans.isIso_app_iff_of_iso _ (upperUnit e₂)
set_option maxHeartbeats 1800000 in
theorem swapBC {B B' : Scheme.{0}} {b : B ⟶ S} {r : B' ⟶ B} {c : B' ⟶ T}
    {d : X ⟶ B} {a : Y ⟶ B'}
    (sq₂ : IsPullback e₂ h₂ g p₂) (sq₁ : IsPullback e₁ h₁ h₂ p₁)
    (sqB : IsPullback c r g b) (sqD : IsPullback a h₁ r d)
    (he : e₁ ≫ e₂ = a ≫ c) (hp : p₁ ≫ p₂ = d ≫ b)
    (hs₂ : BC sq₂) (hB : BC sqB) (hD : BC sqD) : BC sq₁ :=
  (cancelBC sq₂ sq₁ (sqD.paste_horiz sqB) he hp hs₂).mp
    ((cancelBC sqB sqD (sqD.paste_horiz sqB) rfl rfl hB).mpr hD)

end
end AstraClean

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeCleanStable
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
namespace AstraClean
noncomputable section



variable {X Z S T Y : Scheme.{0}} {g : T ⟶ S} {p : Z ⟶ S} {e : Y ⟶ T} {h : Y ⟶ Z}

set_option maxHeartbeats 1250000 in
lemma Universal.comp [IsOpenImmersion g] [QuasiCompact g] (hg : Universal g p)
    {a : X ⟶ Z} (ha : Stable a) : Universal g (a ≫ p) := by
  intro U d j sq
  have t := IsPullback.of_hasPullback g p
  have t' := sq.of_right' t
  refine (cancelBC t t' sq ?_ rfl (hg t)).mpr (ha (pullback.snd g p) t')
  exact t.lift_fst .. 
set_option maxHeartbeats 1250000 in
lemma Stable.comp (hp : Stable p) {a : X ⟶ Z} (ha : Stable a) : Stable (a ≫ p) := by
  intro T g _ _
  exact Universal.comp (hp g) ha
set_option maxHeartbeats 1250000 in
lemma Universal.restrict {a : X ⟶ Z} (hg : Universal g p) (ha : Universal g (a ≫ p))
    (sq : IsPullback e h g p) : Universal h a := by
  intro U r j t
  exact (cancelBC sq t (t.paste_horiz sq) rfl rfl (hg sq)).mp (ha (t.paste_horiz sq))
set_option maxHeartbeats 1250000 in
theorem localBC {ι : Type} {U V : ι → Scheme.{0}} (a : ∀ i, U i ⟶ Z) [∀ i, Etale (a i)]
    (ha : ∀ x : Z, ∃ (i : ι) (y : U i), (a i).base y = x)
    (f : ∀ i, U i ⟶ V i) (b : ∀ i, V i ⟶ S) [∀ i, Etale (b i)]
    (w : ∀ i, f i ≫ b i = a i ≫ p)
    (hlocal : ∀ i, Universal (pullback.snd g (b i)) (f i)) : Universal g p := by
  intro U₀ e h sq
  let c i := pullback.fst g (b i)
  let g' i := pullback.snd g (b i)
  refine Etale.isIso_baseChange_app_of_etale_cover (AstraPower.R 0) a ha f b w c g'
    (fun i => IsPullback.of_hasPullback ..) (fun i => pullback.fst (g' i) (f i)) 
    (fun i => pullback.snd (g' i) (f i)) (fun i => IsPullback.of_hasPullback ..) sq (ptUnit T) ?_
  intro i
  exact (NatTrans.isIso_app_iff_of_iso _ (upperUnit (c i))).mpr (hlocal i (IsPullback.of_hasPullback ..))

end
end AstraClean


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeChartOpen
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace AstraClean


variable {X S T Z Y : Scheme} {g : T ⟶ S} {p : Z ⟶ S} 
set_option maxHeartbeats 1450000 in
theorem cutPull [IsOpenImmersion g]
    {r : X ⟶ Y} [IsOpenImmersion r] {f : Y ⟶ S} 
    (hr : f ⁻¹' Set.range g = Set.range r) :
    ∃ c, IsPullback c r g f := by
  have h : Set.range (r ≫ f).base ⊆ Set.range g.base := by
    rintro _ ⟨x,rfl⟩
    change r x ∈ f ⁻¹' Set.range g
    rw [hr]
    exact ⟨x,rfl⟩
  refine ⟨IsOpenImmersion.lift g (r ≫ f) h,
     IsOpenImmersion.isPullback _ _ _ _ (IsOpenImmersion.lift_fac _ _ h).symm ?_⟩
  ext x
  exact Set.ext_iff.mp hr x
variable {I k K : Type} [Fintype I] [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 1450000 in
theorem chartBC (u : I → K) {D : Scheme} (jA : D ⟶ Spec (.of (MvPolynomial (Fin 1) k))) [IsOpenImmersion jA] 
    (hform : ∀ {Y : Scheme} (r : Y ⟶ Spec (.of (MvPolynomial (Fin 1) k))) (i : I), Form u i r → Universal jA r)
    [IsOpenImmersion g] {ι : Type} {U V : ι → Scheme} (a : ∀ i, U i ⟶ Z)
    [∀ i, IsOpenImmersion (a i)] (ha : ∀ x : Z, ∃ (i : ι) (y : U i), a i y = x)
    (f : ∀ i, U i ⟶ V i) (b : ∀ i, V i ⟶ S) [∀ i, IsOpenImmersion (b i)]
    (w : ∀ i, f i ≫ b i = a i ≫ p)
    (hc : ∀ i, ∃ (t : I) (r : V i ⟶ Spec (.of (MvPolynomial (Fin 1) k))), Form u t r ∧
       Form u t (f i ≫ r) ∧ r ⁻¹' Set.range jA = b i ⁻¹' Set.range g) :
    Universal g p := by
  apply localBC a ha f b w
  intro i
  obtain ⟨t,r,h,h',hr⟩ := hc i
  obtain ⟨c,hs⟩ := cutPull (r:=pullback.snd g (b i)) (hr.trans (Scheme.Pullback.range_snd ..).symm)
  exact Universal.restrict (hform r t h) (hform _ t h') hs

end AstraClean

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFormAlgebra
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace AstraClean
noncomputable section


variable {R k I K : Type} [CommRing R] [Field k] [Field K] [Algebra k K] [Fintype I]
    {Y : Scheme} {S : Type} [CommRing S]
set_option maxHeartbeats 1500000 in
lemma paramPush {k A : Type} [CommRing k] [CommRing A] (φ : k →+* A) (I : Type) :
    IsPushout (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial I k))
      (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial I A))
      (CommRingCat.ofHom (MvPolynomial.map φ)) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun t => CommRingCat.ofHom (MvPolynomial.eval₂Hom t.inl.hom
      (fun i => t.inr.hom (MvPolynomial.X i)))) ?_ ?_ ?_⟩⟩
  · apply CommRingCat.hom_ext
    apply RingHom.ext; intro c
    exact (MvPolynomial.map_C φ c).symm
  · intro t
    apply CommRingCat.hom_ext
    ext c
    exact MvPolynomial.eval₂Hom_C _ _ _
  · intro t
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.eval₂Hom t.inl.hom _ (MvPolynomial.map φ (MvPolynomial.C c)) = _
      rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
      exact congrArg (fun f => CommRingCat.Hom.hom f c) t.condition
    · intro i
      change MvPolynomial.eval₂Hom t.inl.hom _ (MvPolynomial.map φ (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
  · intro t m h₁ h₂
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change m.hom (MvPolynomial.C c) = MvPolynomial.eval₂Hom t.inl.hom _ (MvPolynomial.C c)
      rw [MvPolynomial.eval₂Hom_C]
      exact congrArg (fun f => CommRingCat.Hom.hom f c) h₁
    · intro i
      change m.hom (MvPolynomial.X i) = MvPolynomial.eval₂Hom t.inl.hom _ (MvPolynomial.X i)
      rw [MvPolynomial.eval₂Hom_X']
      have h := congrArg (fun f => CommRingCat.Hom.hom f (MvPolynomial.X i)) h₂
      change m.hom (MvPolynomial.map φ (MvPolynomial.X i)) = _ at h
      rw [MvPolynomial.map_X] at h
      exact h


set_option maxHeartbeats 1500000 in
abbrev specMap (ρ : R →+* S) := Spec.map (CommRingCat.ofHom ρ)
set_option maxHeartbeats 1500000 in
lemma val_comp (a : Y ⟶ Spec (.of S)) (φ : R →+* S) (x : R) :
    val (a ≫ specMap φ) x = val a (φ x) := by
  unfold val specMap
  rw [Scheme.Hom.comp_appTop, ←Category.assoc, ←Scheme.ΓSpecIso_inv_naturality]
  rfl
set_option maxHeartbeats 1500000 in
lemma val_inj {a b : Y ⟶ Spec (.of S)} (h : val a = val b) : a = b :=
  ext_to_Spec (CommRingCat.hom_ext h)
set_option maxHeartbeats 1500000 in
theorem formFactor (ρ : k →+* R) (z : I → R)
    (u : I → K) (a : Y ⟶ Spec (.of R)) (e : Y ⟶ Spec (.of K))
    (h : IsPullback a e (specMap ρ) (specMap (algebraMap k K)))
    (p : Y ⟶ Spec (.of (MvPolynomial (Fin 1) k))) (h₁ : p ≫ specMap C = a ≫ specMap ρ)
    (h₂ : val p (X 0) = ∑ j, val a (z j) * val e (u j)) :
    ∃ c : Y ⟶ Spec (.of (MvPolynomial I R)), 
      IsPullback c e (specMap (MvPolynomial.map ρ)) (specMap (aeval u).toRingHom) ∧
      p = c ≫ specMap (left ρ z) := by
  let τ : MvPolynomial I k →+* K := (aeval u).toRingHom
  let b := specMap (MvPolynomial.map (σ:=I) ρ)
  let f := specMap (C : R →+* MvPolynomial I R)
  have t : IsPullback f b (specMap ρ) (specMap C) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (paramPush ρ I))
  have eτ : specMap τ ≫ specMap (C : k →+* MvPolynomial I k) = specMap (algebraMap k K) := by
    rw [specMap,specMap,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun i => MvPolynomial.aeval_C u i))
  let c := t.lift a (e ≫ specMap τ) (by rw [Category.assoc,eτ,h.w])
  have cf : c ≫ f = a := t.lift_fst ..
  have cb : c ≫ b = e ≫ specMap τ := t.lift_snd ..
  have ca (x : R) : val c (C x) = val a x := by
    exact (val_comp c (C : R →+* MvPolynomial I R) x).symm.trans (congrArg (fun d => val d x) cf)
  have cx (i : I) : val c (X i) = val e (u i) := by
    have h' := congrArg (fun d => val d (X i)) cb
    dsimp only [b,τ] at h'
    rw [val_comp,val_comp,map_X] at h'
    exact h'.trans (congrArg (val e) (MvPolynomial.aeval_X _ _))
  refine ⟨c,IsPullback.of_right (by rw [cf,eτ]; exact h) cb t,?_⟩
  apply val_inj
  apply MvPolynomial.ringHom_ext
  · intro x
    have h' := congrArg (fun d => val d x) h₁
    rw [val_comp,val_comp] at h'
    rw [h',val_comp,left,eval₂Hom_C,RingHom.comp_apply,ca]
  · intro j
    rw [Subsingleton.elim j 0,h₂,val_comp,left,eval₂Hom_X',coord,map_sum]
    simp only [map_mul,ca,cx]

end
end AstraClean

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFormSplit
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace AstraClean
noncomputable section


variable {k I : Type} [Field k] [Fintype I] {Y : Scheme}
set_option maxHeartbeats 1300000 in
lemma polynomialFT (R I : Type) [CommRing R] [Finite I] :
    LocallyOfFiniteType (specMap (C : R →+* MvPolynomial I R)) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType R (MvPolynomial I R))
set_option maxHeartbeats 1300000 in
theorem splitForm {p : Y ⟶ Spec (.of (MvPolynomial (Fin 1) k))} (i : I)
    (hp : letI := alg k I; Form (ξ k I) i p) :
    ∃ (Z T : Scheme) (c : Y ⟶ Z) (e : Y ⟶ Spec (.of (Ω k I))) (σ : Z ⟶ Spec (.of (Param k I)))
      (q : Z ⟶ Spec (.of (MvPolynomial (Fin 1) k))) (r : Z ⟶ T) (t : T ⟶ Spec (.of k)), 
      LocallyOfFiniteType t ∧ QuasiCompact t ∧ IsPullback c e σ (specMap (γ k I)) ∧
      IsPullback q r (specMap C) t ∧ p = c ≫ q := by
  classical
  letI := alg k I
  obtain ⟨R,hR,ρ,z,a,e,hi,hρ,h,h₁,h₂⟩ := hp
  obtain ⟨c,hc,he⟩ := formFactor ρ z (ξ k I) a e h p h₁ h₂
  have ha : (aeval (R:=k) (ξ k I)).toRingHom = γ k I := by
    apply MvPolynomial.ringHom_ext
    · intro x; exact aeval_C _ _
    · intro j; exact aeval_X _ _
  rw [ha] at hc
  refine ⟨_,_,c,e,_,specMap (left ρ z),specMap (right (R:=R) i),specMap (entry ρ i),?_,?_,hc,?_,he⟩
  · have : LocallyOfFiniteType (specMap ρ) := hρ
    have := polynomialFT R (J i)
    have ht : specMap (entry ρ i) = specMap (C : R →+* B (R:=R) i) ≫ specMap ρ :=
      Spec.map_comp (CommRingCat.ofHom ρ) (CommRingCat.ofHom (C : R →+* B (R:=R) i))
    rw [ht];infer_instance
  · exact quasiCompact_of_compactSpace _
  · exact isPullback_SpecMap_of_isPushout _ _ _ _ (cylinder ρ z i hi)

end
end AstraClean

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeStableFrom
section
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace AstraClean
noncomputable section


variable {k I : Type} [Field k] [Fintype I] {D : Scheme.{0}}

set_option maxHeartbeats 1200000 in
def ProductBC (j : D ⟶ (Spec (.of (MvPolynomial (Fin 1) k)))) : Prop :=
  ∀ {Z T : Scheme} (q : Z ⟶ (Spec (.of (MvPolynomial (Fin 1) k)))) (r : Z ⟶ T) (t : T ⟶ Spec (.of k)),
    LocallyOfFiniteType t → QuasiCompact t → IsPullback q r (specMap C) t → Universal j q

set_option maxHeartbeats 1200000 in
theorem stableFrom (hn : (2:k) ≠ 0) {j : D ⟶ (Spec (.of (MvPolynomial (Fin 1) k)))} [IsOpenImmersion j]
    [QuasiCompact j] (h : ProductBC j) {Y : Scheme}
    (p : Y ⟶ (Spec (.of (MvPolynomial (Fin 1) k)))) (i : I) (hp : letI := alg k I; Form (ξ k I) i p) :
    Universal j p := by
  obtain ⟨Z,T,c,e,σ,q,r,t,ht,hq,hc,hs,rfl⟩ := splitForm i hp
  exact Universal.comp (h q r t ht hq hs) (genericStable hc hn)


end
end AstraClean


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBridgeCleanDerived
section
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
namespace AstraClean
noncomputable section




variable {X Y U W : Scheme.{0}} {p : Y ⟶ X} {g : U ⟶ X} {e : W ⟶ U} {h : W ⟶ Y}
set_option maxHeartbeats 1100000 in
theorem unboundedOfBC (sq : IsPullback e h g p) (hs : BC sq) :
    IsIso ((derivedBaseChangeMap (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq).app
      ((DerivedCategory.singleFunctor (Sheaf U.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))) 0).obj (𝟙_ _))) := by
  apply (Etale.isIso_derivedBaseChangeMap_app_ι_obj_iff (ModuleCat.{1} (AstraPower.R 0)) sq.toCommSq (ptUnit U)).mpr
  rw [← Etale.baseChange_eq_derivedBaseChangeMapPlus]
  exact hs

end
end AstraClean

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFullCleanDerived
section

end
