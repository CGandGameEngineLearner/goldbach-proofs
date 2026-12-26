import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Constant
import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXMain
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Cohomology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.CompactSupportAdicConstant
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.LowerShriekIndependence
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceResidual
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ZetaFunction.TraceFormula
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ZetaFunction.Weights
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ZetaLinearAlgebra.FrobeniusModule.Map

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXWToActualFrobenius
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraK2
namespace AstraG12
noncomputable section


private theorem actualIsoFrobenius {k : Type} [Field k] [Finite k]
    {M N : rawWeil (𝟙 (Spec (.of k)))} (e : M ≅ N) (hM : finiteQ M) (hN : finiteQ N) :
    Nonempty ((asF M hM).Equiv (asF N hN)) := by
  let φ := (sectionsQ (k := k)).mapIso e
  let l := LinearEquiv.ofBijective φ.hom.hom
    (ConcreteCategory.bijective_of_isIso φ.hom)
  exact ⟨⟨l, fun x ↦ eqF e.hom hM hN x⟩⟩


set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
private theorem nativeCompactComplexIso {k : Type} [Field k] [Finite k]
    [Fact (ringChar k ≠ 2)] {X : Scheme.{0}}
    [X.Over (Spec (CommRingCat.of k))]
    [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    [QuasiCompact (X ↘ Spec (CommRingCat.of k))]
    (c : Compactification (X ↘ Spec (CommRingCat.of k))) :
    letI : HasDerivedCategory.{1} (rawWeil (X ↘ Spec (CommRingCat.of k))) := rawDerivedOne _
    letI : HasDerivedCategory.{1} (rawWeil c.g) := rawDerivedOne _
    letI : HasDerivedCategory.{1} (rawWeil (𝟙 (Spec (.of k)))) := rawDerivedOne _
    Nonempty
      ((((WeilComplex.derivedLowerShriek k 2 (X ↘ Spec (CommRingCat.of k))).obj
        (WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k 2 X))).obj) ≅
      (show DerivedCategory.{1} (rawWeil c.g) ⥤ DerivedCategory.{1} (rawWeil (𝟙 (Spec (.of k)))) from
        (rawΓ c.g).rightDerivedFunctor).obj
        ((show DerivedCategory.{1} (rawWeil (X ↘ Spec (CommRingCat.of k))) ⥤
          DerivedCategory.{1} (rawWeil c.g) from (shrink c).mapDerivedCategory).obj
          ((DerivedCategory.singleFunctor.{1} _ 0).obj (constantQ (X ↘ Spec (CommRingCat.of k)))))) := by
  letI : c.Z.Over (Spec (CommRingCat.of k)) := ⟨c.g⟩
  letI : c.g.IsOver (Spec (CommRingCat.of k)) := ⟨Category.comp_id c.g⟩
  letI : c.i.IsOver (Spec (CommRingCat.of k)) := ⟨c.comm.symm⟩
  obtain ⟨e⟩ := WeilComplex.nonempty_derivedLowerShriek_comp_ι_iso
    (k₀ := k) (l := 2) (f := X ↘ Spec (CommRingCat.of k)) c.i c.g c.comm
  exact ⟨e.app (WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k 2 X))⟩




set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
theorem wCompactToActual {k : Type} [Field k] [Finite k]
    [Fact (ringChar k ≠ 2)] {X : Scheme.{0}}
    [X.Over (Spec (CommRingCat.of k))]
    [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    [QuasiCompact (X ↘ Spec (CommRingCat.of k))]
    (c : Compactification (X ↘ Spec (CommRingCat.of k)))
    (fd : ∀ i, finiteQ (compactOne c i)) (i : ℤ) :
    Nonempty (((WeilSheaf.adicConstant k 2 X).compactlySupportedCohomology i).Equiv
      (actual c fd i)) := by
  let D := (WeilComplex.derivedLowerShriek k 2 (X ↘ Spec (CommRingCat.of k))).obj
    (WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k 2 X))
  let F := (WeilComplex.homologySheaf i).obj D
  let M : rawWeil (𝟙 (Spec (.of k))) := F.obj
  have hM : finiteQ M := F.finiteDimensional_globalSections
  obtain ⟨e⟩ := nativeCompactComplexIso c
  letI : HasDerivedCategory.{1} (rawWeil (𝟙 (Spec (.of k)))) := rawDerivedOne _
  let H := DerivedCategory.homologyFunctor.{1} (rawWeil (𝟙 (Spec (.of k)))) i
  have h : M ≅ compactOne c i := H.mapIso e
  exact actualIsoFrobenius h hM (fd i)

end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXClosePerScheme
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section

section PerScheme
variable {k : Type} [Field k] [Fintype k] [Fact (ringChar k ≠ 2)]
  {X : Scheme.{0}} {g : X ⟶ Spec (CommRingCat.of k)}


private theorem actualPointGLOver
    [X.Over (Spec (CommRingCat.of k))] [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))] [QuasiCompact (X ↘ Spec (CommRingCat.of k))]
    (c : Compactification (X ↘ Spec (CommRingCat.of k))) (fd : ∀ i, finiteQ (compactOne c i)) :
    PointGL (actual c fd) ((X ↘ Spec (CommRingCat.of k)).pointCount 1) := by
  have h := WeilSheaf.pointCount_eq_finsum_trace_compactlySupportedCohomology
    (k₀ := k) (l := 2) (X := X) (m := 1) (by decide)
  unfold PointGL
  refine h.trans (congrArg (fun f : ℤ → PadicAlgCl 2 ↦ ∑ᶠ i, f i) (funext ?_))
  intro i
  obtain ⟨e⟩ := wCompactToActual (k := k) (X := X) c fd i
  simpa only [pow_one, tr] using
    congrArg (fun z : PadicAlgCl 2 => (i.negOnePow : Int) • z) (e.trace_frobeniusEnd_pow 1).symm


theorem actualPointGL
    (hl : IsSeparated g) (hf : LocallyOfFiniteType g) (hq : QuasiCompact g)
    (c : Compactification g) (fd : ∀ i, finiteQ (compactOne c i)) :
    PointGL (actual c fd) (g.pointCount 1) := by
  letI ov : X.Over (Spec (CommRingCat.of k)) := ⟨g⟩
  let : IsSeparated (X ↘ Spec (CommRingCat.of k)) := hl
  let : LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k)) := hf
  let : QuasiCompact (X ↘ Spec (CommRingCat.of k)) := hq
  exact actualPointGLOver (k := k) (X := X) c fd


theorem actualWeights
    (hl : IsSeparated g) (hf : LocallyOfFiniteType g) (hq : QuasiCompact g)
    (c : Compactification g) (fd : ∀ i, finiteQ (compactOne c i))
    (ι : PadicAlgCl 2 →+* ℂ) (i : ℤ) :
    (actual c fd i).HasWeightsAtMost ι (Fintype.card k) i := by
  letI ov : X.Over (Spec (CommRingCat.of k)) := ⟨g⟩
  let : IsSeparated (X ↘ Spec (CommRingCat.of k)) := hl
  let : LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k)) := hf
  let : QuasiCompact (X ↘ Spec (CommRingCat.of k)) := hq
  obtain ⟨e⟩ := @wCompactToActual k _ _ _ X ov hl hf hq c fd i
  have h := WeilSheaf.hasWeightsAtMostOver_compactlySupportedCohomology_adicConstant
    (k₀ := k) (l := 2) (X := X) ι i
  intro α hα
  have hwα := FrobeniusModule.hasEigenvalue_of_surjective
    e.toLinearEquiv.toLinearMap e.map_frobenius e.toLinearEquiv.surjective hα
  simpa only [Nat.card_eq_fintype_card] using h α hwα

end PerScheme


end
end AstraG12

end
end
