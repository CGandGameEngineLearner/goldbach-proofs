import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXGLTransport
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.LowerShriekIndependence
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Constant
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.LowerShriekFunctoriality
import Mathlib.AlgebraicGeometry.Morphisms.Finite

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXG19ChosenCompact
section
section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AstraK2
namespace AstraG12
noncomputable section


theorem nativeChosenCompact
    {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {X : Scheme.{0}} [X.Over (Spec (CommRingCat.of k))]
    [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    [QuasiCompact (X ↘ Spec (CommRingCat.of k))]
    (c : Compactification (X ↘ Spec (CommRingCat.of k))) (K : WeilComplex k 2 X) :
    Nonempty
      ((((WeilComplex.derivedLowerShriek k 2 (X ↘ Spec (CommRingCat.of k))).obj K).obj) ≅
        (rShriek c).obj K.obj) := by
  let : c.Z.Over (Spec (CommRingCat.of k)) := ⟨c.g⟩
  let : c.g.IsOver (Spec (CommRingCat.of k)) := ⟨Category.comp_id c.g⟩
  let : c.i.IsOver (Spec (CommRingCat.of k)) := ⟨c.comm.symm⟩
  obtain ⟨e⟩ := WeilComplex.nonempty_derivedLowerShriek_comp_ι_iso
    (k₀ := k) (l := 2) (f := X ↘ Spec (CommRingCat.of k)) c.i c.g c.comm
  exact ⟨e.app K⟩

end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraG19NativeFiniteShriekComposition
section
section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
namespace AstraG12
noncomputable section
universe u



theorem nativeFiniteShriekComposition
    (k : Type u) [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [Y.Over (Spec (CommRingCat.of k))]
    (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of k))] [IsFinite p]
    [IsSeparated (Y ↘ Spec (CommRingCat.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k))]
    [QuasiCompact (Y ↘ Spec (CommRingCat.of k))]
    (K : WeilComplex k 2 X) :
    Nonempty
      ((WeilComplex.derivedLowerShriek k 2 (p ≫ (Y ↘ Spec (CommRingCat.of k)))).obj K ≅
        (WeilComplex.derivedLowerShriek k 2 (Y ↘ Spec (CommRingCat.of k))).obj
          ((WeilComplex.derivedLowerStar p).obj K)) := by
  let g := Y ↘ Spec (CommRingCat.of k)
  obtain ⟨e⟩ := WeilComplex.nonempty_derivedLowerShriek_comp_iso
    (k₀ := k) (l := 2) p g
  let H := WeilComplex.derivedLowerShriek k 2 g
  exact ⟨e.app K ≪≫ H.mapIso (WeilComplex.derivedLowerShriekObjIsoDerivedLowerStar p K)⟩

end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXG19NativeCompFinite
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraK2
namespace AstraG12
noncomputable section


private theorem composeNativeEndpoints {C : Type*} [Category* C] {a b x y : C}
    (ha : Nonempty (a ≅ x)) (he : Nonempty (a ≅ b)) (hb : Nonempty (b ≅ y)) :
    Nonempty (x ≅ y) := by
  obtain ⟨i⟩ := ha; obtain ⟨e⟩ := he; obtain ⟨j⟩ := hb
  exact ⟨i.symm ≪≫ e ≪≫ j⟩

theorem nativeCompFiniteOne
    {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {X Y : Scheme.{0}} {g : Y ⟶ Spec (CommRingCat.of k)}
    (p : X ⟶ Y) [IsFinite p] [QuasiCompact g]
    (c : Compactification g) (d : Compactification (p ≫ g)) :
    CompFiniteOne p c d := by
  let S := Spec (CommRingCat.of k)
  let : X.Over S := ⟨p ≫ g⟩
  let : Y.Over S := ⟨g⟩
  let : p.IsOver S := ⟨rfl⟩
  let : IsSeparated (Y ↘ Spec (CommRingCat.of k)) := by
    change IsSeparated g
    exact c.comm.symm ▸ (inferInstance : IsSeparated (c.i ≫ c.g))
  let : LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k)) := by
    change LocallyOfFiniteType g
    exact c.comm.symm ▸ (inferInstance : LocallyOfFiniteType (c.i ≫ c.g))
  let : QuasiCompact (Y ↘ Spec (CommRingCat.of k)) := by
    change QuasiCompact g
    infer_instance
  let : IsSeparated (X ↘ Spec (CommRingCat.of k)) := by
    change IsSeparated (p ≫ g)
    exact d.comm.symm ▸ (inferInstance : IsSeparated (d.i ≫ d.g))
  let : LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k)) := by
    change LocallyOfFiniteType (p ≫ g)
    exact d.comm.symm ▸ (inferInstance : LocallyOfFiniteType (d.i ≫ d.g))
  let : QuasiCompact (X ↘ Spec (CommRingCat.of k)) := by
    change QuasiCompact (p ≫ g)
    infer_instance
  let K := WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k 2 X)
  let K' := (WeilComplex.derivedLowerStar p).obj K
  obtain ⟨e⟩ := nativeFiniteShriekComposition k p K
  let I := (WeilComplex.objectProperty k 2 S).ι
  exact composeNativeEndpoints (nativeChosenCompact (k := k) (X := X) d K)
    ⟨I.mapIso e⟩ (nativeChosenCompact (k := k) (X := Y) c K')


end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXFiniteActual
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section



section
variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
    {g : Y ⟶ Spec (.of k)} (p : X ⟶ Y)


set_option maxHeartbeats 300000 in
theorem choosePaired [Fact (ringChar k ≠ 2)] [IsFinite p] [LocallyOfFinitePresentation p] [QuasiCompact g] 
   (c : Compactification g) : ∃ d : Compactification (p ≫ g), CompFiniteOne p c d := by
  obtain ⟨d,q,hq,sq,h⟩ := compatibleCompact p c
  exact ⟨d,nativeCompFiniteOne p c d⟩
end
variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)














set_option maxHeartbeats 300000 in
theorem actualFiniteComparison (hn : (2:k) ≠ 0) (c : Compactification (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))) :
    ∃ d : Compactification (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))), 
      ∀ i ∈ Finset.Icc (0:ℤ) (2 * L:ℤ),
        Nonempty ((compactQ c i).obj ((rawPush (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r))).obj (constantQ (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))))) ≅ compactOne d i) := by
  have hq := (actualDomains L r a b D hs hb hd hD hn).1.qc
  have : AlgebraicGeometry.Etale (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) := zeroEtale L r a b D hs hb hd hD hn
  let : Fact (ringChar k ≠ 2) := ⟨fun h ↦ hn (by exact (CharP.cast_eq_zero_iff k (ringChar k) 2).mpr (by rw [h]))⟩
  obtain ⟨d,h⟩ := choosePaired (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) c
  exact ⟨d,finiteOnActual L r a b D hs hb hd hD hn c d h⟩

end
end AstraG12

end
end
