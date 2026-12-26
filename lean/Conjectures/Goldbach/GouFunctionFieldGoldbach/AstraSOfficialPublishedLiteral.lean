import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXGLTransport
import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXPairing
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSTransfer
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceWeilRetract
import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXFiniteActual
import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXHigh
import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXAllPowers
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.PlusCompatibility
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.GeometricPoint
import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXZeroLimits
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXClosePerScheme
import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXCanonical
import Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_SawinDegOne

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXRankTransport
section
section
open CategoryTheory Limits Endofunctor Abelian AlgebraicGeometry Scheme AlgebraicGeometry.ProEtale
open AstraK2 AstraG12
open scoped AlgebraicGeometry.ProEtale
namespace GWXCompact
noncomputable section

local instance (priority := 2000) gouUniqueGWXRankTransportAlias1 {Cg : Type*} [Category Cg]
    [HasZeroMorphisms Cg] [CategoryWithHomology Cg] (sg : ShortComplex Cg) :
    sg.HasHomology := CategoryWithHomology.hasHomology sg
local instance (priority := 2000) gouUniqueGWXRankTransportAlias2 {Cg : Type*} [Category Cg]
    [HasZeroMorphisms Cg] {sg : ShortComplex Cg} [sg.HasHomology] :
    sg.HasLeftHomology := ShortComplex.hasLeftHomology_of_hasHomology





variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}} {π : Y ⟶ Spec (.of k)}
  {K : rawWeil π} (I : InjectiveResolution K) (n : ℕ)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4500 in
def rankTransport {S : Scheme.{0}} (J : Sh S ⥤ Sh π.geometricFiber) [J.Additive]
    (e : J.obj (adicConstantSheafAb 2 S) ≅ (forgetAb π).obj K)
    (hs : ∀ x : (PadicAlgCl 2), J.map (adicScalar 2 S x) ≫ e.hom = e.hom ≫ (smulNatTrans π x).app K) :
    rational J n ≃ₗ[(PadicAlgCl 2)] row I n :=
  transportLinear J n (F := (forgetAb π).obj K)
    (V := ((I.cocomplex.sc n).map (globalSectionsWeilFunctor π)).homology)
    (extAddEquivHomology I n) (fun x => (smulNatTrans π x).app K)
    (extAddEquivHomology_comp_smul I n) e hs

end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXSectionsRank
section
section
open CategoryTheory Limits Endofunctor Abelian AlgebraicGeometry Scheme AlgebraicGeometry.ProEtale
open AstraK2 AstraG12
open scoped AlgebraicGeometry.ProEtale
namespace GWXCompact
noncomputable section

local instance (priority := 2000) gouUniqueGWXSectionsRankAlias1 {Cg : Type*} [Category Cg]
    [HasZeroMorphisms Cg] [CategoryWithHomology Cg] (sg : ShortComplex Cg) :
    sg.HasHomology := CategoryWithHomology.hasHomology sg
local instance (priority := 2000) gouUniqueGWXSectionsRankAlias2 {Cg : Type*} [Category Cg]
    [HasZeroMorphisms Cg] {sg : ShortComplex Cg} [sg.HasHomology] :
    sg.HasLeftHomology := ShortComplex.hasLeftHomology_of_hasHomology





variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}} {π : Y ⟶ Spec (.of k)}
  {K : rawWeil π} (I : InjectiveResolution K) (n : ℕ)

variable {g : X ⟶ Spec (.of k)} (c : Compactification g)
set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4500 in
abbrev jBar := Scheme.Hom.geometricFiberMap c.i c.comm.symm



set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4500 in
theorem rankEquiv (n : ℕ) :
    Nonempty (rational (supp (jBar c)) n ≃ₗ[(PadicAlgCl 2)]
      (sectionsQ (k:=k)).obj (compactOne c n)) := by
  let M := (shrink c).obj (constantQ g)
  let I := injectiveResolution M
  let e : (supp (jBar c)).obj (adicConstantSheafAb 2 g.geometricFiber) ≅ (forgetAb c.g).obj M :=
    shriekAbIso (jBar c) (AdicSheaf.unit 2 g.geometricFiber)
  let hsm : ∀ x, (supp (jBar c)).map (adicScalar 2 g.geometricFiber x) ≫ e.hom =
      e.hom ≫ (smulNatTrans c.g x).app M := fun x => by
    rw [shriekAdicScalar]
    exact shriekAbIso_scalar _ _ _
  letI : HasDerivedCategory.{1} (rawWeil g) := rawDerivedOne g
  letI : HasDerivedCategory.{1} (rawWeil c.g) := rawDerivedOne c.g
  letI : HasDerivedCategory.{1} (rawWeil (𝟙 (Spec (.of k)))) := rawDerivedOne _
  let G : DerivedCategory.{1} (rawWeil c.g) ⥤ DerivedCategory.{1} (rawWeil (𝟙 (Spec (.of k)))) :=
    (rawΓ c.g).rightDerivedFunctor
  let D : DerivedCategory.{1} (rawWeil (𝟙 (Spec (.of k)))) := G.obj (singleQ M)
  let H := DerivedCategory.homologyFunctor.{1} (rawWeil (𝟙 (Spec (.of k)))) (n : ℤ)
  let eH : compactOne c n ≅ H.obj D :=
    H.mapIso (rShrinkSingle c (constantQ g))
  let eL : (sectionsQ (k:=k)).obj (compactOne c n) ≃ₗ[(PadicAlgCl 2)]
      (sectionsQ (k:=k)).obj (H.obj D) :=
    ((sectionsQ (k:=k)).mapIso eH).toLinearEquiv
  let h : (sectionsQ (k:=k)).obj (compactOne c n) ≃ₗ[(PadicAlgCl 2)] row I n :=
    eL.trans (sectionsLinear I n)
  exact ⟨(rankTransport I n (supp (jBar c)) e hsm).trans h.symm⟩


end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXSplit
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section


open Scheme.Hom
set_option maxHeartbeats 2000000 in
theorem involution_transfer {k : Type} [Field k] [Finite k]
    {X Y : Scheme.{0}} (g : Y ⟶ Spec (.of k)) (p : X ⟶ Y)
    [IsFinite p] [Surjective p] [AlgebraicGeometry.Etale p]
    (t : X ⟶ X) (e : t ≫ p = p) (sq : t ≫ t = 𝟙 _) (fld : DeckOverFields p t) :
    IsSplitMono (rawIn g p) := by
  have ht : t ≫ p ≫ g = p ≫ g := by rw [← Category.assoc,e]
  let u := geometricFiberMap p (f:=p ≫ g) (g:=g) rfl
  let v := geometricFiberMap t (f:=p ≫ g) (g:=p ≫ g) ht
  have : IsFinite u := geometricFiberMap_of_isStableUnderBaseChange (P := @IsFinite) p rfl ‹_›
  have : Surjective u := geometricFiberMap_of_isStableUnderBaseChange (P := @Surjective) p rfl ‹_›
  have : AlgebraicGeometry.Etale u :=
    geometricFiberMap_of_isStableUnderBaseChange (P := @AlgebraicGeometry.Etale) p rfl ‹_›
  refine splitWithDeck g p v ?_ ?_ (geometricFields p rfl t ht fld) (invFrob t ht)
  · unfold v
    apply geometricFiber_hom_ext g
    · simp only [Category.assoc,geometricFiberMap_comp_geometricFiberProj,
        geometricFiberMap_comp_geometricFiberProj_assoc,e]
    · simp only [Category.assoc,geometricFiberMap_comp_geometricFiberToAlgebraicClosure]
  · unfold v
    apply geometricFiber_hom_ext (p ≫ g)
    · simp only [Category.assoc,geometricFiberMap_comp_geometricFiberProj,
        geometricFiberMap_comp_geometricFiberProj_assoc,sq,Category.comp_id,Category.id_comp]
    · simp only [Category.assoc,geometricFiberMap_comp_geometricFiberToAlgebraicClosure,Category.id_comp]

variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)












set_option maxHeartbeats 2000000 in
theorem splitUnitActual (hn : (2:k) ≠ 0) :
    ∃ f : constantQ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) ⟶ (rawPush (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r))).obj (constantQ (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))),
      ∃ r' : (rawPush (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r))).obj (constantQ (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))) ⟶ constantQ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))), f ≫ r' = 𝟙 _ := by
  have : Surjective (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) := ⟨πonto _ _⟩
  have : AlgebraicGeometry.Etale (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) := zeroEtale L r a b D hs hb hd hD hn
  obtain ⟨⟨⟨r',h⟩⟩⟩ := involution_transfer (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) (deck _ _) (deckπ _ _) (deckSq _ _) (πfields _ _)
  exact ⟨rawIn (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)),r',h⟩

end
end AstraG12
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXTransfer
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section


open Scheme.Hom
variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)















set_option maxHeartbeats 2000000 in
theorem compactSplitOnGWX (hn : (2:k) ≠ 0) (c : Compactification (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))) :
    ∃ d : Compactification (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))), ∀ i : ℤ,
      ∃ f : compactOne c i ⟶ compactOne d i,
        ∃ r' : compactOne d i ⟶ compactOne c i, f ≫ r' = 𝟙 _ := by
  have hq := (actualDomains L r a b D hs hb hd hD hn).1.qc
  have : AlgebraicGeometry.Etale (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) := zeroEtale L r a b D hs hb hd hD hn
  let : Fact (ringChar k ≠ 2) := ⟨fun h ↦ hn (by exact (CharP.cast_eq_zero_iff k (ringChar k) 2).mpr (by rw [h]))⟩
  obtain ⟨d,h⟩ := choosePaired (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) c
  obtain ⟨u,v,hv⟩ := splitUnitActual L r a b D hs hb hd hD hn
  refine ⟨d,fun i => ?_⟩
  obtain ⟨e⟩ := fromCompFiniteOne (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) c d h i
  let H := compactQ c i
  refine ⟨H.map u ≫ e.hom, e.inv ≫ H.map v, ?_⟩
  rw [Category.assoc,Iso.hom_inv_id_assoc,← H.map_comp,hv,H.map_id]


set_option maxHeartbeats 2000000 in
theorem actualTransfer (hn : (2:k) ≠ 0) :
    ∃ (c : Compactification (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))) (d : Compactification (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))), ∀ i : ℤ,
      ∃ f : compactOne c i ⟶ compactOne d i,
        ∃ r' : compactOne d i ⟶ compactOne c i, f ≫ r' = 𝟙 _ := by
  obtain ⟨c⟩ := (gwx_compact L r a b D hs hb hd hD).1
  exact ⟨c,compactSplitOnGWX L r a b D hs hb hd hD hn c⟩

end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXFrontier
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section




open PolynomialGoldbach PolynomialGoldbach.Balance AstraLane AstraOdd
open AstraPower AstraUCT AstraMod AstraMod.Family
section Input
variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)





















set_option maxHeartbeats 210000 in
set_option maxRecDepth 4096 in
theorem growthToBase (i : ℤ) (d : ℕ) (h : Growth (finiteHc ((AlgebraicClosure k)) ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))) i) d)
    (u : SmallU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (unit ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) : Scheme)) i) :
    d = bU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (unit ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) : Scheme)) i u :=
  (growth_iff (realize ((AlgebraicClosure k)) _ i _ u) d).mp (transferGrowth (zeroBase ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) i) h)

set_option maxHeartbeats 210000 in
set_option maxRecDepth 4096 in
theorem growthToCover (i : ℤ) (d : ℕ) (h : Growth (finiteHc ((AlgebraicClosure k)) (((π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) (((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ zeroMap ((AlgebraicClosure k)) L r)) ≫ ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))))) i) d)
    (w : SmallU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (cover (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι)) i) :
    d = bU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (cover (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι)) i w :=
  (growth_iff (realize ((AlgebraicClosure k)) _ i _ w) d).mp (transferGrowth (zeroCover ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) i) h)




set_option maxHeartbeats 210000 in
set_option maxRecDepth 4096 in
def pickU : Compactification (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) := (gwx_compact L r a b D hs hb hd hD).1.some

set_option maxHeartbeats 210000 in
set_option maxRecDepth 4096 in
def pickZ (hn : (2:k) ≠ 0) : Compactification (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))) :=
  Classical.choose (actualFiniteComparison L r a b D hs hb hd hD hn (pickU L r a b D hs hb hd hD))




set_option maxHeartbeats 210000 in
set_option maxRecDepth 4096 in
def Arithmetic (ι : PadicAlgCl 2 →+* ℂ) (hn : (2:k) ≠ 0) : Prop :=
  ∃ (u : ∀ i, finiteQ (compactOne (pickU L r a b D hs hb hd hD) i)) (z : ∀ i, finiteQ (compactOne ((pickZ L r a b D hs hb hd hD) hn) i)),
      (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))).pointCount 1 : PadicAlgCl 2) = ∑ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), altTr (actual (pickU L r a b D hs hb hd hD) u) i ∧
      (((((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))).pointCount 1 : PadicAlgCl 2) = ∑ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), altTr (actual ((pickZ L r a b D hs hb hd hD) hn) z) i ∧
      (∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), i ≤ ((2*(L:ℤ)-((L/2-5:ℕ):ℤ))) → ∀ α ∈ residual (actual (pickU L r a b D hs hb hd hD) u i) (actual ((pickZ L r a b D hs hb hd hD) hn) z i),
          ‖ι α‖ ≤ (Fintype.card k : ℝ)^((i:ℝ)/2)) ∧
      (∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), Growth (finiteHc ((AlgebraicClosure k)) ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))) i) (AstraDiff.b (actual (pickU L r a b D hs hb hd hD) u i))) ∧
      (∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), Growth (finiteHc ((AlgebraicClosure k)) (((π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) (((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ zeroMap ((AlgebraicClosure k)) L r)) ≫ ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))))) i) (AstraDiff.b (actual ((pickZ L r a b D hs hb hd hD) hn) z i)))

set_option maxHeartbeats 210000 in
set_option maxRecDepth 4096 in
theorem fill {ι : PadicAlgCl 2 →+* ℂ} (ho : Odd (Fintype.card k)) (hL : 8 ≤ L)
    (ha : ∀ t, a t ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (hdet : ∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = D)
    (hr : (∑ t, (b t).natDegree) = r)
    (hn : (2:k) ≠ 0)
    (h : Arithmetic L r a b D hs hb hd hD ι hn) :
    Nonempty (Ledger L r a b D hs hb hd hD ι) := by
  obtain ⟨u,z,hu,hz,hw,su,sz⟩ := h
  refine ⟨⟨(pickU L r a b D hs hb hd hD),(pickZ L r a b D hs hb hd hD) hn,u,z,splitUnitActual L r a b D hs hb hd hD hn,?_,hu,hz,hw,?_,?_,
    highActual L r a b D hs hb hd hD ho hL ha hcop hdet hr⟩⟩
  · exact Classical.choose_spec (actualFiniteComparison L r a b D hs hb hd hD hn (pickU L r a b D hs hb hd hD))
  · exact fun i hi => growthToBase L r a b D hs hb hd hD i _ (su i hi)
  · exact fun i hi => growthToCover L r a b D hs hb hd hD i _ (sz i hi)

end Input


set_option maxHeartbeats 210000 in
set_option maxRecDepth 4096 in
def Frontier (ι : PadicAlgCl 2 →+* ℂ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (s : ℕ) (hs : 1 ≤ s), s ≤ 2 → ∀ (a b : Fin s → F[X]) (N : F[X]) (L r : ℕ),
   N.Monic → 91 ≤ N.natDegree → 8 ≤ L → L ≤ N.natDegree → N.natDegree ≤ 4 * L + 5 →
   (∀ i, a i ≠ 0) → (∀ i, (b i).Monic) →
   (∀ i, (b i).natDegree ≤ N.natDegree) →
   (∀ i, (a i).natDegree + L ≤ (b i).natDegree) →
   (∀ i, IsCoprime (a i) (b i)) → IsCoprime (∏ i, a i) N →
   (∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = N) →
   (∑ i, (b i).natDegree) = r →
   ∀ (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
     (hN : N ≠ 0), ∀ hn : (2:F) ≠ 0, Arithmetic L r a b N hs hb hd hN ι hn


set_option maxHeartbeats 210000 in
set_option maxRecDepth 4096 in
theorem long_of_frontier (h : ∀ ι, Frontier ι) : FineLongLarge := by
  apply long_of_ledger
  intro ι F _ _ q ho hq s hs ht a b N L r mN d hL hL' hD hn hm hdeg hp hc hcop hdet hr hb hd hN
  have ne : (2:F) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_odd_card ho)
  exact fill L r a b N hs hb hd hN ho hL hn hc hdet hr ne
    (h ι F ho hq s hs ht a b N L r mN d hL hL' hD hn hm hdeg hp hc hcop hdet hr hb hd hN ne)

end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXPropagate
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section





open AstraMod.Family
variable {k : Type} [Field k] {X Y : Scheme.{0}}
    {g : Y ⟶ Spec (.of k)} {L : ℕ}




set_option maxHeartbeats 2200000 in
theorem geometryOnModel {f : X ⟶ Spec (CommRingCat.of (AlgebraicClosure k))} (a : GLDomain g L)
    (e : X ≅ g.geometricFiber) (h : e.hom ≫ g.geometricFiberToAlgebraicClosure = f) :
    CompactSpace g.geometricFiber ∧ QuasiSeparatedSpace g.geometricFiber ∧
    IsSeparated f ∧ SmoothOfRelativeDimension L f := by
  have : IsSeparated g := a.sep
  have : QuasiCompact g := a.qc
  letI : MorphismProperty.IsStableUnderBaseChange
      (@IsSeparated : MorphismProperty Scheme.{0}) := inferInstance
  have : IsSeparated g.geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback g (Scheme.specAlgebraicClosure k).hom)
      a.sep
  have : CompactSpace g.geometricFiber :=
    QuasiCompact.compactSpace_of_compactSpace g.geometricFiberToAlgebraicClosure
  have : QuasiSeparatedSpace g.geometricFiber :=
    quasiSeparatedSpace_of_quasiSeparated g.geometricFiberToAlgebraicClosure
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{0} L) :=
    smoothOfRelativeDimension_isStableUnderBaseChange (n := L)
  have : SmoothOfRelativeDimension L g.geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback g (Scheme.specAlgebraicClosure k).hom)
      a.sm
  rw [← h]
  refine ⟨inferInstance,inferInstance,inferInstance,?_⟩
  simpa only [Nat.zero_add] using
    (inferInstance : SmoothOfRelativeDimension (0+L) (e.hom ≫ g.geometricFiberToAlgebraicClosure))

end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXConsume
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section



section Digest
variable {k : Type} [Field k] [Fintype k] {L : ℕ} {Y X : Scheme.{0}}
    {g : Y ⟶ Spec (.of k)} (c : Compactification g) (ι : PadicAlgCl 2 →+* ℂ)











set_option maxHeartbeats 1600000 in
structure AdicSource (L : ℕ) (upper : ℤ → Prop) where
  D :
    letI : HasDerivedCategory.{1} (rawWeil (𝟙 (Spec (.of k)))) := rawDerivedOne _
    DerivedCategory.{1} (rawWeil ((𝟙 (Spec (.of k)))))
  j :
    letI : HasDerivedCategory.{1} (rawWeil (𝟙 (Spec (.of k)))) := rawDerivedOne _
    D ≅ overR c
  h :
    letI : HasDerivedCategory.{1} (rawWeil (𝟙 (Spec (.of k)))) := rawDerivedOne _
    ∀ i, finiteQ ((DerivedCategory.homologyFunctor.{1} _ i).obj D)
  M : ℤ → ((FrobeniusModule.{1,0} (PadicAlgCl 2)))
  hm : ∀ i, M i = asF _ (h i)
  gl : (g.pointCount 1 : ((PadicAlgCl 2))) = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) •
    LinearMap.trace ((PadicAlgCl 2)) _ ((M i).frobeniusEnd ^ (1:ℕ))
  cut : ∀ i : ℤ, i < 0 ∨ 2 * (L:ℤ) < i → Subsingleton (M i).carrier
  weights : ∀ i ∈ Finset.Icc (0:ℤ) (2 * L:ℤ), upper i → (M i).HasWeightsAtMostOver k ι i
  dual : ∀ i ∈ Finset.Icc (0:ℤ) (2 * L:ℤ), ∀ n : ℕ, i + (n:ℤ) = 2*(L:ℤ) →
    ∃ (T O : ((FrobeniusModule.{1,0} (PadicAlgCl 2)))) (P : (M i).carrier →ₗ[((PadicAlgCl 2))] T.carrier →ₗ[((PadicAlgCl 2))] ((PadicAlgCl 2))), P.IsPerfPair ∧
      Nonempty (T.carrier ≃ₗ[((PadicAlgCl 2))] O.carrier) ∧
      Nonempty (AdicConstantH 2 g.geometricFiber n ≃ₗ[((PadicAlgCl 2))] O.carrier)

set_option maxHeartbeats 1600000 in
theorem consume (a : GLDomain g L) {f : X ⟶ Spec (.of ((AlgebraicClosure k)))} [HasCompactification f]
    (e : X ≅ g.geometricFiber) (he : e.hom ≫ g.geometricFiberToAlgebraicClosure = f)
    (hn : (2:((AlgebraicClosure k))) ≠ 0)
    (pu : IsSeparated f → SmoothOfRelativeDimension L f → ∀ m, UnitPurity ((AlgebraicClosure k)) m f (2*L))
    (upper : ℤ → Prop) (t : AdicSource c ι L upper) :
    ∃ fd : ∀ i, finiteQ (compactOne c i),
      (g.pointCount 1 : ((PadicAlgCl 2))) = ∑ i ∈ ((Finset.Icc (0:ℤ) (2 * L:ℤ))), altTr (actual c fd) i ∧
      (∀ i ∈ ((Finset.Icc (0:ℤ) (2 * L:ℤ))), upper i → (actual c fd i).HasWeightsAtMostOver k ι i) ∧
      (∀ i ∈ ((Finset.Icc (0:ℤ) (2 * L:ℤ))), Growth (finiteHc ((AlgebraicClosure k)) f i) (AstraDiff.b (actual c fd i))) := by
  obtain ⟨qc,qs,sep,sm⟩ := geometryOnModel a e he
  obtain ⟨fd,eq⟩ := actualViaModel c t.j t.h
  have eM (i : ℤ) : Nonempty ((t.M i).Equiv (actual c fd i)) := by rw [t.hm]; exact eq i
  refine ⟨fd,glCut fd ?_ ?_,?_,?_⟩
  · refine t.gl.trans (finsum_congr fun i => ?_)
    obtain ⟨u⟩ := eM i
    rw [u.trace_frobeniusEnd_pow]
  · intro i hi
    obtain ⟨u⟩ := eM i
    have : Subsingleton (t.M i).carrier := t.cut i hi
    exact u.toLinearEquiv.surjective.subsingleton
  · intro i hi h α hα
    obtain ⟨u⟩ := eM i
    exact t.weights i hi h α (u.symm.hasEigenvalue hα)
  · intro i hi
    obtain ⟨u⟩ := eM i
    rw [AstraDiff.b,← u.toLinearEquiv.finrank_eq]
    exact compact_growth_via_pair e hn (pu sep sm) i hi (t.M i) (t.dual i hi)

end Digest
end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXGate
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section




open PolynomialGoldbach PolynomialGoldbach.Balance AstraLane AstraOdd
open AstraPower AstraUCT AstraMod AstraMod.Family
section Input
variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)



























set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
def Needs (ι : PadicAlgCl 2 →+* ℂ) (hn : (2:k) ≠ 0) : Prop :=
  (IsSeparated ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))) → SmoothOfRelativeDimension L ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))) → ∀ m, UnitPurity ((AlgebraicClosure k)) m ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))) (2*L)) ∧
  (IsSeparated (((π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) (((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ zeroMap ((AlgebraicClosure k)) L r)) ≫ ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))))) → SmoothOfRelativeDimension L (((π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) (((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ zeroMap ((AlgebraicClosure k)) L r)) ≫ ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))))) → ∀ m, UnitPurity ((AlgebraicClosure k)) m (((π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) (((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ zeroMap ((AlgebraicClosure k)) L r)) ≫ ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))))) (2*L)) ∧
  Nonempty (AdicSource (pickU L r a b D hs hb hd hD) ι L (fun _ => False)) ∧
  Nonempty (AdicSource ((pickZ L r a b D hs hb hd hD) hn) ι L (fun i => i ≤ ((2*(L:ℤ)-((L/2-5:ℕ):ℤ)))))

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem sameHc {ι : PadicAlgCl 2 →+* ℂ} {hn : (2:k) ≠ 0}
    (w : Needs L r a b D hs hb hd hD ι hn) :
    Arithmetic L r a b D hs hb hd hD ι hn := by
  obtain ⟨pu,pz,⟨u⟩,⟨z⟩⟩ := w
  obtain ⟨eu,ez,su,sz,_⟩ := actualFibres L r a b D hs hb hd hD
  obtain ⟨du,dz⟩ := actualDomains L r a b D hs hb hd hD hn
  have hn' : (2:((AlgebraicClosure k))) ≠ 0 := by simpa only [map_ofNat,map_zero] using (((algebraMap k ((AlgebraicClosure k))))).injective.ne hn
  obtain ⟨fdU,hu,_,ru⟩ := consume (pickU L r a b D hs hb hd hD) ι du eu su hn' pu _ u
  obtain ⟨fdZ,hz,hw,rz⟩ := consume ((pickZ L r a b D hs hb hd hD) hn) ι dz ez sz hn' pz _ z
  exact ⟨fdU,fdZ,hu,hz,fun i hi h => lowOnSubtraction (A:=actual (pickU L r a b D hs hb hd hD) fdU i) (hw i hi h),ru,rz⟩

end Input

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
def Outstanding (ι : PadicAlgCl 2 →+* ℂ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (s : ℕ) (hs : 1 ≤ s), s ≤ 2 → ∀ (a b : Fin s → F[X]) (N : F[X]) (L r : ℕ),
   N.Monic → 91 ≤ N.natDegree → 8 ≤ L → L ≤ N.natDegree → N.natDegree ≤ 4 * L + 5 →
   (∀ i, a i ≠ 0) → (∀ i, (b i).Monic) →
   (∀ i, (b i).natDegree ≤ N.natDegree) →
   (∀ i, (a i).natDegree + L ≤ (b i).natDegree) →
   (∀ i, IsCoprime (a i) (b i)) → IsCoprime (∏ i, a i) N →
   (∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = N) →
   (∑ i, (b i).natDegree) = r →
   ∀ (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
     (hN : N ≠ 0), ∀ hn : (2:F) ≠ 0, Needs L r a b N hs hb hd hN ι hn





set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem large_from_sources (h : ∀ ι, Outstanding ι) : FineLongLarge := by
  apply long_of_frontier
  intro ι F _ _ q ho hq s hs ht a b N L r mN d hL hL' hD hn hm hdeg hp hc hcop hdet hr hb hd hN ne
  exact sameHc L r a b N hs hb hd hN
    (h ι F ho hq s hs ht a b N L r mN d hL hL' hD hn hm hdeg hp hc hcop hdet hr hb hd hN ne)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem fine_from_sources (h : ∀ ι, Outstanding ι) : FineLong :=
  fineLong_of_large (large_from_sources h)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem target_from_sources (s : FineShort) (h : ∀ ι, Outstanding ι) :
    PolynomialGoldbach.Target :=
  target_of_short_and_large_long s (large_from_sources h)



end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXRankGate
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section




open PolynomialGoldbach PolynomialGoldbach.Balance AstraLane AstraOdd
open AstraPower AstraUCT AstraMod AstraMod.Family
section Input
variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)



























set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem bothPure (hn : (2:k) ≠ 0) (m : ℕ) :
    UnitPurity ((AlgebraicClosure k)) m ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))) (2*L) ∧ UnitPurity ((AlgebraicClosure k)) m (((π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) (((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ zeroMap ((AlgebraicClosure k)) L r)) ≫ ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))))) (2*L) := by
  have hn' : (2:((AlgebraicClosure k))) ≠ 0 := by simpa only [map_ofNat,map_zero] using (((algebraMap k ((AlgebraicClosure k))))).injective.ne hn
  have : LocallyOfFiniteType (aC ((AlgebraicClosure k)) (Fin L)) := ftC ((AlgebraicClosure k)) (Fin L)
  have : IsLocallyNoetherian (aff ((AlgebraicClosure k)) (Fin L)) :=
    LocallyOfFiniteType.isLocallyNoetherian (aC ((AlgebraicClosure k)) (Fin L))
  have : QuasiCompact ((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) := inferInstance
  have : AlgebraicGeometry.Etale (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) (((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ zeroMap ((AlgebraicClosure k)) L r)) := zeroEtale L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs
    (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD) hn'
  exact GWXLine.affineOpenAndCover ((AlgebraicClosure k)) hn' m L ((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) (((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ zeroMap ((AlgebraicClosure k)) L r))

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
def AdicInputs (ι : PadicAlgCl 2 →+* ℂ) (hn : (2:k) ≠ 0) : Prop :=
  Nonempty (AdicSource (pickU L r a b D hs hb hd hD) ι L (fun _ => False)) ∧
  Nonempty (AdicSource ((pickZ L r a b D hs hb hd hD) hn) ι L (fun i => i ≤ ((2*(L:ℤ)-((L/2-5:ℕ):ℤ)))))

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem usePure {ι : PadicAlgCl 2 →+* ℂ} {hn : (2:k) ≠ 0}
    (w : AdicInputs L r a b D hs hb hd hD ι hn) :
    Arithmetic L r a b D hs hb hd hD ι hn :=
  sameHc L r a b D hs hb hd hD
    ⟨fun _ _ m => (bothPure L r a b D hs hb hd hD hn m).1,
     fun _ _ m => (bothPure L r a b D hs hb hd hD hn m).2, w⟩



end Input

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
def AdicOnly (ι : PadicAlgCl 2 →+* ℂ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (s : ℕ) (hs : 1 ≤ s), s ≤ 2 → ∀ (a b : Fin s → F[X]) (N : F[X]) (L r : ℕ),
   N.Monic → 91 ≤ N.natDegree → 8 ≤ L → L ≤ N.natDegree → N.natDegree ≤ 4 * L + 5 →
   (∀ i, a i ≠ 0) → (∀ i, (b i).Monic) →
   (∀ i, (b i).natDegree ≤ N.natDegree) →
   (∀ i, (a i).natDegree + L ≤ (b i).natDegree) →
   (∀ i, IsCoprime (a i) (b i)) → IsCoprime (∏ i, a i) N →
   (∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = N) →
   (∑ i, (b i).natDegree) = r →
   ∀ (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
     (hN : N ≠ 0), ∀ hn : (2:F) ≠ 0, AdicInputs L r a b N hs hb hd hN ι hn





set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem large_from_adic (h : ∀ ι, AdicOnly ι) : FineLongLarge := by
  apply long_of_frontier
  intro ι F _ _ q ho hq s hs ht a b N L r mN d hL hL' hD hn hm hdeg hp hc hcop hdet hr hb hd hN ne
  exact usePure L r a b N hs hb hd hN
    (h ι F ho hq s hs ht a b N L r mN d hL hL' hD hn hm hdeg hp hc hcop hdet hr hb hd hN ne)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem fine_from_adic (h : ∀ ι, AdicOnly ι) : FineLong :=
  fineLong_of_large (large_from_adic h)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem target_from_adic (s : FineShort) (h : ∀ ι, AdicOnly ι) :
    PolynomialGoldbach.Target :=
  target_of_short_and_large_long s (large_from_adic h)



end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXOrdRank
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section




open PolynomialGoldbach PolynomialGoldbach.Balance AstraLane AstraOdd
open AstraPower AstraUCT AstraMod AstraMod.Family
set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
def complementaryRank {k : Type} [Field k] {Y : Scheme.{0}}
    (g : Y ⟶ Spec (.of k)) (L : ℕ) (i : ℤ) : ℕ :=
  Module.finrank (PadicAlgCl 2) (AdicConstantH 2 g.geometricFiber (2*(L:ℤ)-i).toNat)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem complementaryGrowth {k : Type} [Field k] [Fintype k] {L : ℕ} {Y X : Scheme.{0}}
    {g : Y ⟶ Spec (.of k)} (a : GLDomain g L)
    {f : X ⟶ Spec (.of (AlgebraicClosure k))} [HasCompactification f]
    (e : X ≅ g.geometricFiber) (he : e.hom ≫ g.geometricFiberToAlgebraicClosure = f)
    (hn : (2:AlgebraicClosure k) ≠ 0)
    (pu : ∀ m, UnitPurity (AlgebraicClosure k) m f (2*L))
    (i : ℤ) (hi : i ≤ 2*(L:ℤ)) :
    Growth (finiteHc (AlgebraicClosure k) f i) (complementaryRank g L i) := by
  obtain ⟨qc,qs,_,_⟩ := geometryOnModel a e he
  have growth := ordinary_untwisted f e hn L pu (2*(L:ℤ)-i).toNat
  rw [show 2*(L:ℤ)-↑(2*(L:ℤ)-i).toNat=i by omega] at growth
  exact growth

section Input
variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)




























set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem rankReal (hn : (2:k) ≠ 0) (i : ℤ) (hi : i ≤ 2*(L:ℤ)) :
    (∀ h : SmallU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (unit ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) : Scheme)) i,
      complementaryRank (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) L i = bU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (unit ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) : Scheme)) i h) ∧
    (∀ h : SmallU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (cover (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι)) i,
      complementaryRank (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))) L i = bU ((AlgebraicClosure k)) L r (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD)) (cover (π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) ((W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι)) i h) := by
  obtain ⟨eu,ez,su,sz,_⟩ := actualFibres L r a b D hs hb hd hD
  obtain ⟨du,dz⟩ := actualDomains L r a b D hs hb hd hD hn
  have hn' : (2:((AlgebraicClosure k))) ≠ 0 := by simpa only [map_ofNat,map_zero] using (((algebraMap k ((AlgebraicClosure k))))).injective.ne hn
  have pu := bothPure L r a b D hs hb hd hD hn
  exact ⟨growthToBase L r a b D hs hb hd hD i _ (complementaryGrowth du eu su hn' (fun m => (pu m).1) i hi),
    growthToCover L r a b D hs hb hd hD i _ (complementaryGrowth dz ez sz hn' (fun m => (pu m).2) i hi)⟩




set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem highRanksAndBetti (ho : Odd (Fintype.card k)) (hL : 8 ≤ L)
    (ha : ∀ t, a t ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (hdet : ∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = D)
    (hr : (∑ t, (b t).natDegree) = r) :
    (∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), ((2*(L:ℤ)-((L/2-5:ℕ):ℤ))) < i → complementaryRank (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))) L i = complementaryRank (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) L i) ∧
    ∑ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), complementaryRank (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))) L i ≤ (1 + 6 * 5^(L + 2*(2*r-s+D.natDegree))) * 2 := by
  have hn : (2:k) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_odd_card ho)
  have hn' : (2:((AlgebraicClosure k))) ≠ 0 := by simpa only [map_ofNat,map_zero] using (((algebraMap k ((AlgebraicClosure k))))).injective.ne hn
  have H := rankReal L r a b D hs hb hd hD hn
  constructor
  · intro i hi hh
    obtain ⟨u,z,hz⟩ := highActual L r a b D hs hb hd hD ho hL ha hcop hdet hr i hi hh
    obtain ⟨eU,eZ⟩ := H i (Finset.mem_Icc.mp hi).2
    exact (eZ z).trans (hz.trans (eU u).symm)
  · have hpos : ∀ i, 0 < (b i).natDegree := by
      intro i
      have h := (hd i).resolve_left (ha i)
      omega
    obtain ⟨_,z,hz⟩ := totalFromSlice L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs
      (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd)
      (Polynomial.map_ne_zero hD) hn' (by omega)
      (fun i => by simpa only [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] using hpos i)
      (by simpa only [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] using hr)
    have bd := (hz ((Finset.Icc (0 : ℤ) (2 * L : ℤ)))).2
    rw [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] at bd
    exact (Finset.sum_le_sum fun i hi => ((H i (Finset.mem_Icc.mp hi).2).2 (z i)).le).trans bd


end Input
end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXRankCutoff
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraPower AstraDiff AstraK2 AstraG12
namespace GWXCompact
noncomputable section


section Fin
variable (k : Type) [Field k] [IsAlgClosed k] (m : ℕ)
  {X : Scheme} (f : X ⟶ (Spec (.of k))) [HasCompactification f] (i d : ℤ)
set_option maxHeartbeats 1500000 in
theorem highCardOne (hn : (2:k) ≠ 0) (h : UnitPurity k m f d) (hi : d < i) :
    Nat.card (finiteHc k f i m) = 1 := by
  letI : HasDerivedCategory.{1} (Sheaf X.smallEtaleTopology (ModuleCat.{1} (R m))) :=
    HasDerivedCategory.ofIsGrothendieckAbelian _
  let L := R(f)_![A m]
  let Y := constantComplex (R m) X
  let B := constantComplex (R m) (Spec (.of k))
  let F := shiftFunctor (DerivedCategoryModule (R m) X) i
  let u : L.obj (Y⟦i⟧) ≅ (L.obj Y)⟦i⟧ := (L.commShiftIso i).app Y
  let v : (rightDerivedUpperShriek (R m) f).obj B ≅ F.obj (Y⟦d-i⟧) :=
    h.some ≪≫ (shiftFunctorAdd' _ (d-i) i d (by omega)).app Y
  let w : (Y⟦i⟧ ⟶ F.obj (Y⟦d-i⟧)) ≃ (Y ⟶ Y⟦d-i⟧) :=
    (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.symm
  let e : ((L.obj Y)⟦i⟧ ⟶ B) ≃ (Y ⟶ Y⟦d-i⟧) :=
    (u.symm.homCongr (Iso.refl B)).trans
      (((rightDerivedUpperShriekAdjunction (R m) f).homEquiv _ _).trans
        (((Iso.refl _).homCongr v).trans w))
  have := compactFinite k f i m hn
  refine (Nat.card_congr (homCpt k f i m).symm).trans
    ((cardOnSpec k m _).trans ((Nat.card_congr e).trans ?_))
  have hl : Y.IsLE 0 := AlgebraicGeometry.Etale.isLE_constantComplex (R m) (X:=X)
  have hg : Y.IsGE 0 := AlgebraicGeometry.Etale.isGE_constantComplex (R m) (X:=X)
  have hs := DerivedCategory.TStructure.t.isGE_shift Y 0 (d-i) (i-d) (by omega)
  have hz (u : Y ⟶ Y⟦d-i⟧) : u = 0 :=
    DerivedCategory.TStructure.t.zero_of_isLE_of_isGE u 0 (i-d) (by omega) hl hs
  have : Subsingleton (Y ⟶ Y⟦d-i⟧) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨0⟩⟩

set_option maxHeartbeats 1500000 in
theorem highGrowthZero (hn : (2:k) ≠ 0) (h : ∀ m, UnitPurity k m f d) (hi : d < i)
    (r : ℕ) (hr : Growth (finiteHc k f i) r) : r = 0 := by
  obtain ⟨m,hm⟩ := hr
  have he := hm m le_rfl
  rw [highCardOne k _ f i d hn (h _) hi, highCardOne k _ f i d hn (h _) hi,one_mul] at he
  exact Nat.pow_right_injective (by decide : 1 < 2) (by simpa only [pow_zero] using he.symm)

end Fin
section Negative
variable {k : Type} [Field k] [Finite k] {Y : Scheme.{0}}
    {g : Y ⟶ Spec (.of k)} (c : Compactification g)

set_option maxHeartbeats 1500000 in
theorem negativeCompact (i : ℤ) (hi : i < 0) :
    Subsingleton ((sectionsQ (k:=k)).obj (compactOne c i)) := by
  letI : HasDerivedCategory.{1} (rawWeil c.g) := rawDerivedOne c.g
  letI : HasDerivedCategory.{1} (rawWeil (𝟙 (Spec (.of k)))) := rawDerivedOne _
  let M := (shrink c).obj (constantQ g)
  let G : DerivedCategory.{1} (rawWeil c.g) ⥤ DerivedCategory.{1} (rawWeil (𝟙 (Spec (.of k)))) :=
    (rawΓ c.g).rightDerivedFunctor
  have hg : (G.obj (singleQ M)).IsGE 0 :=
    (rawΓ c.g).isGE_rightDerivedFunctor_obj_singleFunctor M
  have hz : IsZero (compactOne c i) :=
    (DerivedCategory.isZero_of_isGE (G.obj (singleQ M)) 0 i hi).of_iso
      ((DerivedCategory.homologyFunctor.{1} _ i).mapIso (rShrinkSingle c (constantQ g)))
  haveI : (sectionsQ (k:=k)).PreservesZeroMorphisms := by unfold sectionsQ; infer_instance
  exact ModuleCat.isZero_iff_subsingleton.mp ((sectionsQ (k:=k)).map_isZero hz)

end Negative
end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXRankActual
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme Opposite
open scoped CategoryTheory.Functor MonoidalCategory
open AstraPower AstraDiff AstraK2 AstraG12
namespace GWXCompact
noncomputable section



variable {k : Type} [Field k] [Fintype k] {L : ℕ} {Y X : Scheme.{0}}
    {g : Y ⟶ Spec (.of k)} (c : Compactification g)




set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 125000 in
theorem rankComparison (a : GLDomain g L)
    {f : X ⟶ Spec (.of ((AlgebraicClosure k)))} [HasCompactification f]
    (e : X ≅ g.geometricFiber) (he : e.hom ≫ g.geometricFiberToAlgebraicClosure = f)
    (hn : (2:((AlgebraicClosure k))) ≠ 0) (n : ℕ) :
    finiteQ (compactOne c n) ∧
    Growth (finiteHc ((AlgebraicClosure k)) f n) (Module.finrank ((PadicAlgCl 2)) (((sectionsQ (k:=k))).obj (compactOne c n))) := by
  obtain ⟨qc,qs,_,_⟩ := geometryOnModel a e he
  have : QuasiCompact g := a.qc
  letI : MorphismProperty.IsStableUnderBaseChange
      (@QuasiCompact : MorphismProperty Scheme.{0}) := inferInstance
  have : QuasiCompact g.geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback g (Scheme.specAlgebraicClosure k).hom)
      a.qc
  have : QuasiCompact f := by
    rw [← he]
    infer_instance
  let j := jBar c
  let p := c.g.geometricFiberToAlgebraicClosure
  letI : MorphismProperty.IsStableUnderBaseChange
      (@IsProper : MorphismProperty Scheme.{0}) := inferInstance
  have hp : IsProper c.g := inferInstance
  have : IsProper p :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback c.g (Scheme.specAlgebraicClosure k).hom)
      hp
  have : CompactSpace c.g.geometricFiber := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace c.g.geometricFiber := quasiSeparatedSpace_of_quasiSeparated p
  have : IsOpenImmersion j := by unfold j jBar; infer_instance
  have : QuasiCompact j := quasiCompact_of_compactSpace j
  have : HasCompactification (j ≫ p) := ⟨⟨⟨_,p,j,rfl,inferInstance,inferInstance⟩⟩⟩
  have hh : e.hom ≫ j ≫ p = f := by
    unfold j jBar p
    rw [Scheme.Hom.geometricFiberMap_comp_geometricFiberToAlgebraicClosure, he]
  have hj : PreservesLimitsOfSize.{1,1} (supp j) :=
    jShriekPreserves j.closedComplement j (by rw [j.range_closedComplement]; exact isCompl_compl.symm)
  have hj' := preservesSmallestLimits_of_preservesLimits (supp j)
  obtain ⟨u⟩ := rankEquiv c n
  have hf := supportedFinite j p hn n
  refine ⟨Module.Finite.equiv u, ?_⟩
  rw [← u.finrank_eq]
  exact supportedGrowth j p e hh hn n


set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 125000 in
theorem actualRanks (a : GLDomain g L)
    {f : X ⟶ Spec (.of ((AlgebraicClosure k)))} [HasCompactification f]
    (e : X ≅ g.geometricFiber) (he : e.hom ≫ g.geometricFiberToAlgebraicClosure = f)
    (hn : (2:((AlgebraicClosure k))) ≠ 0) (pu : ∀ m, UnitPurity ((AlgebraicClosure k)) m f (2*L)) :
    ∃ fd : ∀ i, finiteQ (compactOne c i),
      (∀ i : ℤ, i < 0 ∨ 2 * (L:ℤ) < i → Subsingleton (actual c fd i).carrier) ∧
      (∀ i ∈ Finset.Icc (0:ℤ) (2 * L:ℤ), Growth (finiteHc ((AlgebraicClosure k)) f i) (AstraDiff.b (actual c fd i))) := by
  have h := rankComparison c a e he hn
  have fd (i : ℤ) : finiteQ (compactOne c i) := by
    by_cases hi : i < 0
    · have := negativeCompact c i hi
      unfold finiteQ
      infer_instance
    · lift i to ℕ using not_lt.mp hi
      exact (h i).1
  refine ⟨fd,?_,?_⟩
  · intro i hi
    rcases hi with hi|hi
    · exact negativeCompact c i hi
    · lift i to ℕ using (by omega : 0 ≤ i)
      have := fd (i:ℤ)
      exact (Module.finrank_eq_zero_iff_of_free ((PadicAlgCl 2)) (((sectionsQ (k:=k))).obj (compactOne c i))).mp
        (highGrowthZero ((AlgebraicClosure k)) f i _ hn pu hi _ (h i).2)
  · intro i hi
    lift i to ℕ using (Finset.mem_Icc.mp hi).1
    exact (h i).2

end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXHighActual
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section




open PolynomialGoldbach PolynomialGoldbach.Balance AstraLane AstraOdd
open AstraPower AstraUCT AstraMod AstraMod.Family
section Input
variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)





























set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem actualHighAndRank (ho : Odd (Fintype.card k)) (hL : 8 ≤ L)
    (ha : ∀ t, a t ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (hdet : ∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = D)
    (hr : (∑ t, (b t).natDegree) = r) (hn : (2:k) ≠ 0) :
    ∃ (u : ∀ i, finiteQ (compactOne (pickU L r a b D hs hb hd hD) i)) (z : ∀ i, finiteQ (compactOne ((pickZ L r a b D hs hb hd hD) hn) i)),
      let A := actual (pickU L r a b D hs hb hd hD) u
      let B := actual ((pickZ L r a b D hs hb hd hD) hn) z
      (∀ i, i < 0 ∨ 2 * (L:ℤ) < i → Subsingleton (A i).carrier ∧ Subsingleton (B i).carrier) ∧
      (∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), Incl (A i) (B i)) ∧
      (∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), ((2*(L:ℤ)-((L/2-5:ℕ):ℤ))) < i → AstraDiff.b (B i) = AstraDiff.b (A i) ∧ residual (A i) (B i) = 0 ∧ tr (B i) = tr (A i)) ∧
      (∑ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), (residual (A i) (B i)).card ≤ (1 + 6 * 5^(L + 2*(2*r-s+D.natDegree))) * 2) ∧
      (∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), Growth (finiteHc ((AlgebraicClosure k)) ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))) i) (AstraDiff.b (A i))) ∧
      (∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), Growth (finiteHc ((AlgebraicClosure k)) (((π (disc L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k))))))) (((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ zeroMap ((AlgebraicClosure k)) L r)) ≫ ((((zeroMap ((AlgebraicClosure k)) L r ⁻¹ᵁ (W (L,r) ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd) (Polynomial.map_ne_zero hD))).ι) ≫ aC ((AlgebraicClosure k)) (Fin L))))) i) (AstraDiff.b (B i))) := by
  obtain ⟨eu,ez,su,sz,_⟩ := actualFibres L r a b D hs hb hd hD
  obtain ⟨du,dz⟩ := actualDomains L r a b D hs hb hd hD hn
  have hn' : (2:((AlgebraicClosure k))) ≠ 0 := by simpa only [map_ofNat,map_zero] using (((algebraMap k ((AlgebraicClosure k))))).injective.ne hn
  have pu := bothPure L r a b D hs hb hd hD hn
  obtain ⟨u,cu,ru⟩ := GWXCompact.actualRanks (pickU L r a b D hs hb hd hD) du eu su hn' (fun m => (pu m).1)
  obtain ⟨z,cz,rz⟩ := GWXCompact.actualRanks ((pickZ L r a b D hs hb hd hD) hn) dz ez sz hn' (fun m => (pu m).2)
  let A := actual (pickU L r a b D hs hb hd hD) u
  let B := actual ((pickZ L r a b D hs hb hd hD) hn) z
  have inc : ∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), Incl (A i) (B i) := by
    intro i hi
    obtain ⟨f,r',h⟩ := splitUnitActual L r a b D hs hb hd hD hn
    obtain ⟨e⟩ := Classical.choose_spec (actualFiniteComparison L r a b D hs hb hd hD hn (pickU L r a b D hs hb hd hD)) i hi
    let H := compactQ (pickU L r a b D hs hb hd hD) i
    refine bySplit (H.map f ≫ e.hom) (e.inv ≫ H.map r') ?_ _ _
    rw [Category.assoc,Iso.hom_inv_id_assoc,← H.map_comp,h,H.map_id]
  refine ⟨u,z,fun i hi => ⟨cu i hi,cz i hi⟩,inc,?_,?_,ru,rz⟩
  · intro i hi h
    obtain ⟨w,y,t⟩ := highActual L r a b D hs hb hd hD ho hL ha hcop hdet hr i hi h
    have eq : AstraDiff.b (B i) = AstraDiff.b (A i) :=
      (growthToCover L r a b D hs hb hd hD i _ (rz i hi) y).trans
        (t.trans (growthToBase L r a b D hs hb hd hD i _ (ru i hi) w).symm)
    have v := residualVanish (inc i hi) eq
    refine ⟨eq,v,sub_eq_zero.mp ?_⟩
    rw [residualTrace (inc i hi),v,Multiset.sum_zero]
  · have hpos : ∀ i, 0 < (b i).natDegree := by
      intro i
      have h := (hd i).resolve_left (ha i)
      omega
    obtain ⟨_,w,hz⟩ := totalFromSlice L r ((fun i => (a i).map ((algebraMap k ((AlgebraicClosure k)))))) ((fun i => (b i).map ((algebraMap k ((AlgebraicClosure k)))))) (D.map ((algebraMap k ((AlgebraicClosure k))))) hs
      (fun i => Polynomial.map_ne_zero (hb i)) (overDegrees L a b hd)
      (Polynomial.map_ne_zero hD) hn' (by omega)
      (fun i => by simpa only [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] using hpos i)
      (by simpa only [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] using hr)
    have bd := (hz ((Finset.Icc (0 : ℤ) (2 * L : ℤ)))).2
    rw [natDegree_map_eq_of_injective (((algebraMap k ((AlgebraicClosure k))))).injective] at bd
    refine (Finset.sum_le_sum fun i hi => ?_).trans bd
    rw [residualCard (inc i hi)]
    exact (Nat.sub_le _ _).trans (growthToCover L r a b D hs hb hd hD i _ (rz i hi) (w i)).le

end Input
end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXTwoInputs
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section




open PolynomialGoldbach PolynomialGoldbach.Balance AstraLane AstraOdd
open AstraPower AstraUCT AstraMod AstraMod.Family
section Input
variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)



























set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
def TraceAndWeights (ι : PadicAlgCl 2 →+* ℂ) (hn : (2:k) ≠ 0) : Prop :=
  ∀ (u : ∀ i, finiteQ (compactOne (pickU L r a b D hs hb hd hD) i)) (z : ∀ i, finiteQ (compactOne ((pickZ L r a b D hs hb hd hD) hn) i)),
    let A := actual (pickU L r a b D hs hb hd hD) u
    let B := actual ((pickZ L r a b D hs hb hd hD) hn) z
    (((((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))).pointCount 1 : PadicAlgCl 2) - ((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))).pointCount 1 =
      ∑ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), (altTr B i - altTr A i) ∧
    ∀ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), i ≤ ((2*(L:ℤ)-((L/2-5:ℕ):ℤ))) → ∀ α ∈ residual (A i) (B i),
      ‖ι α‖ ≤ (Fintype.card k : ℝ)^((i:ℝ)/2)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem packetMinimal (ho : Odd (Fintype.card k)) (hL : 8 ≤ L)
    (ha : ∀ t, a t ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (hdet : ∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = D)
    (hr : (∑ t, (b t).natDegree) = r) {hn : (2:k) ≠ 0}
    {ι : PadicAlgCl 2 →+* ℂ} (h : TraceAndWeights L r a b D hs hb hd hD ι hn) :
    ∃ β : ℕ, β ≤ (1 + 6 * 5^(L + 2*(2*r-s+D.natDegree))) * 2 ∧
      |deviation L r a b D hs hb hd hD| ≤ (β : ℝ) *
        (Fintype.card k : ℝ)^((L : ℝ) - ((L/2-5 : ℕ) : ℝ) / 2) := by
  obtain ⟨u,z,_,inc,hv,bd,_⟩ :=
    actualHighAndRank L r a b D hs hb hd hD ho hL ha hcop hdet hr hn
  let A := actual (pickU L r a b D hs hb hd hD) u
  let B := actual ((pickZ L r a b D hs hb hd hD) hn) z
  obtain ⟨gl,hw⟩ := h u z
  have est := estimateResidual (ι:=ι) (q:=Fintype.card k) (L:=L) (c:=L/2-5)
    A B ((Finset.Icc (0 : ℤ) (2 * L : ℤ))) Fintype.card_pos gl inc (fun i hi hh => (hv i hi hh).1) hw
  refine ⟨∑ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), (AstraDiff.b (B i) - AstraDiff.b (A i)), ?_, ?_⟩
  · refine (Finset.sum_le_sum (s:=((Finset.Icc (0 : ℤ) (2 * L : ℤ)))) fun i hi => ?_).trans bd
    exact (residualCard (inc i hi)).ge
  · rw [pcGeo,pcGeo] at est
    exact est

end Input
set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
def FinalInputs (ι : PadicAlgCl 2 →+* ℂ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (s : ℕ) (hs : 1 ≤ s), s ≤ 2 → ∀ (a b : Fin s → F[X]) (N : F[X]) (L r : ℕ),
   N.Monic → 91 ≤ N.natDegree → 8 ≤ L → L ≤ N.natDegree → N.natDegree ≤ 4 * L + 5 →
   (∀ i, a i ≠ 0) → (∀ i, (b i).Monic) →
   (∀ i, (b i).natDegree ≤ N.natDegree) →
   (∀ i, (a i).natDegree + L ≤ (b i).natDegree) →
   (∀ i, IsCoprime (a i) (b i)) → IsCoprime (∏ i, a i) N →
   (∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = N) →
   (∑ i, (b i).natDegree) = r →
   ∀ (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
     (hN : N ≠ 0), ∀ hn : (2:F) ≠ 0, TraceAndWeights L r a b N hs hb hd hN ι hn





set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem large_from_two (h : ∀ ι, FinalInputs ι) : FineLongLarge := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  apply of_balanced
  apply trace_of_geometric
  intro F _ _ q ho hq s hs ht a b N L r mN d hL hL' hD hn hm hdeg hp hc hcop hdet hr hb hd hN
  have ne : (2:F) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_odd_card ho)
  exact packetMinimal L r a b N hs hb hd hN ho hL hn hc hdet hr
    (h ι F ho hq s hs ht a b N L r mN d hL hL' hD hn hm hdeg hp hc hcop hdet hr hb hd hN ne)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem fine_from_two (h : ∀ ι, FinalInputs ι) : FineLong :=
  fineLong_of_large (large_from_two h)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem target_from_two (s : FineShort) (h : ∀ ι, FinalInputs ι) :
    PolynomialGoldbach.Target := target_of_short_and_large_long s (large_from_two h)




end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXCloseGLine
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section

open PolynomialGoldbach PolynomialGoldbach.Balance AstraLane AstraOdd
open AstraPower AstraUCT AstraMod AstraMod.Family
section Input
variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)


























set_option maxHeartbeats 950000 in

theorem traceAndWeightsNative (ι : PadicAlgCl 2 →+* ℂ) (hn : (2:k) ≠ 0)
    (ho : Odd (Fintype.card k)) (hL : 8 ≤ L)
    (ha : ∀ t, a t ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (hdet : ∀ t, t ≠ ⟨0,hs⟩ → a ⟨0,hs⟩ * b t - a t * b ⟨0,hs⟩ = D)
    (hr : (∑ t, (b t).natDegree) = r) :
    TraceAndWeights L r a b D hs hb hd hD ι hn := by
  let : Fact (ringChar k ≠ 2) := ⟨ringChar_ne_two_of_odd_card ho⟩
  obtain ⟨u₀,z₀,hzero,hinc,_⟩ := actualHighAndRank L r a b D hs hb hd hD
    ho hL ha hcop hdet hr hn
  obtain ⟨du,dz⟩ := actualDomains L r a b D hs hb hd hD hn
  intro u z
  have hu : PointGL (actual (pickU L r a b D hs hb hd hD) u) (((((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))).pointCount 1) :=
    actualPointGL du.sep du.ft du.qc (pickU L r a b D hs hb hd hD) u
  have hz : PointGL (actual ((pickZ L r a b D hs hb hd hD) hn) z) (((((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))).pointCount 1) :=
    actualPointGL dz.sep dz.ft dz.qc ((pickZ L r a b D hs hb hd hD) hn) z
  have hwinU : Window (actual (pickU L r a b D hs hb hd hD) u) ((Finset.Icc (0 : ℤ) (2 * L : ℤ))) := by
    intro i hi
    have hout : i < 0 ∨ 2*(L:ℤ) < i := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hi
      exact hi
    let : Subsingleton (actual (pickU L r a b D hs hb hd hD) u i).carrier := (hzero i hout).1
    exact Module.finrank_zero_iff.mpr inferInstance
  have hwinZ : Window (actual ((pickZ L r a b D hs hb hd hD) hn) z) ((Finset.Icc (0 : ℤ) (2 * L : ℤ))) := by
    intro i hi
    have hout : i < 0 ∨ 2*(L:ℤ) < i := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hi
      exact hi
    let : Subsingleton (actual ((pickZ L r a b D hs hb hd hD) hn) z i).carrier := (hzero i hout).2
    exact Module.finrank_zero_iff.mpr inferInstance
  constructor
  · rw [sum_GL _ hz hwinZ, sum_GL _ hu hwinU, Finset.sum_sub_distrib]
  · intro i hi _
    exact weight_to_residual (hinc i hi) i
      (actualWeights dz.sep dz.ft dz.qc ((pickZ L r a b D hs hb hd hD) hn) z ι i)
end Input

set_option maxHeartbeats 600000 in
theorem finalInputs_unconditional (ι : PadicAlgCl 2 →+* ℂ) : FinalInputs ι := by
  intro F _ _ q ho hq s hs ht a b N L r mN d hL hL' hD ha hm hdeg hp hcop hc hdet hr hb hd hN ne
  exact traceAndWeightsNative L r a b N hs hb hd hN ι ne ho hL ha hcop hdet hr

theorem gLine_fineLongLarge : FineLongLarge :=
  large_from_two finalInputs_unconditional

theorem gLine_fineLong : FineLong :=
  fine_from_two finalInputs_unconditional



end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSOfficialFineShortWithG
section
section
noncomputable section
namespace AstraSOfficialFineShort
theorem target_of_official (hAP : OfficialPositiveDegreeAP) :
    PolynomialGoldbach.Target :=
  target_of_official_and_fineLong hAP AstraG12.gLine_fineLong
end AstraSOfficialFineShort


end
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSOfficialTwoDegreeWithG
section
section
noncomputable section
open Polynomial PolynomialGoldbach
open scoped Classical
noncomputable local instance gouUniqueAstraSOfficialTwoDegreeWithGAlias1 (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance gouUniqueAstraSOfficialTwoDegreeWithGAlias2 (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg


namespace AstraSOfficialFineShort


set_option maxRecDepth 4096 in
def OfficialTwoDegreeAP : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], let q : ℝ := Fintype.card K
  Odd (Fintype.card K) → 10 ^ 200 < Fintype.card K →
    ∃ B : ℝ, 0 < B ∧
      ∀ (n j : ℕ) (g a : Polynomial K), 2 ≤ j → j ≤ 5 * n / 6 →
        g.Monic → g.natDegree = j → Squarefree g → IsCoprime a g →
        |(∑ c : Fin n → K, if g ∣ officialMon n c - a then
            officialWeight (officialMon n c) else 0) -
          q ^ n / officialPhi j g| ≤
          B * q ^ (((n - j : ℕ) : ℝ) *
            (1 - ((1 : ℝ) / 2 - Real.logb q (352 * Real.exp 1))))



set_option maxRecDepth 4096 in
theorem positive_degree_of_official_two (hAP : OfficialTwoDegreeAP) :
    OfficialPositiveDegreeAP := by
  intro K _ _ q hodd hq
  obtain ⟨B,hB,hBF⟩ := hAP K hodd hq
  refine ⟨B+1, by linarith, ?_⟩
  intro n j g a hj hwin hg hd hsq hcop
  by_cases htwo : 2 ≤ j
  · have hmain := hBF n j g a htwo hwin hg hd hsq hcop
    refine hmain.trans ?_
    apply mul_le_mul_of_nonneg_right (by linarith)
    positivity
  · have hj1 : j = 1 := by omega
    rw [hj1] at hwin hd ⊢
    have hn : 1 ≤ n := by omega
    rw [official_sum_eq_original, officialPhi_eq_polyPhi hg hd hsq]
    have hmem : g ∈ monics K 1 := (mem_monics g 1).mpr ⟨hg,hd⟩
    rw [sawin_deg_one_exact_error hn hmem hcop.symm]
    have hq2 : (2 : ℝ) ≤ q := by
      change (2 : ℝ) ≤ (Fintype.card K : ℝ)
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.one_lt_card (α := K)))
    have herr : 1 / (q - 1) ≤ (1 : ℝ) := by
      rw [div_le_one (by linarith)]
      linarith
    have hexp : (1 : ℝ) ≤ 352 * Real.exp 1 := by
      have h : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      linarith
    have hlog : 0 ≤ Real.logb q (352 * Real.exp 1) := by
      unfold Real.logb
      exact div_nonneg (Real.log_nonneg hexp) (Real.log_nonneg (by linarith))
    have hpow : (1 : ℝ) ≤ q ^ (((n - 1 : ℕ) : ℝ) *
        (1 - ((1 : ℝ) / 2 - Real.logb q (352 * Real.exp 1)))) := by
      apply Real.one_le_rpow (by linarith)
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    calc
      _ ≤ (1 : ℝ) := herr
      _ = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (by linarith) hpow (by norm_num) (by linarith)

set_option maxRecDepth 4096 in
theorem target_of_official_two (hAP : OfficialTwoDegreeAP) : PolynomialGoldbach.Target :=
  target_of_official (positive_degree_of_official_two hAP)

end AstraSOfficialFineShort





end
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSOfficialPublishedLiteral
section
section
noncomputable section
open Polynomial
open scoped BigOperators Classical
namespace AstraSOfficialFineShort



def OfficialPublishedLiteral : Prop := (by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F],
      let q : ℝ := Fintype.card F
      Odd (Fintype.card F) → 10 ^ 200 < Fintype.card F →
      let low := fun (k : ℕ) (c : Fin k → F) =>
        ∑ i : Fin k, Polynomial.monomial i.val (c i)
      let mon := fun (k : ℕ) (c : Fin k → F) =>
        (Polynomial.X : Polynomial F) ^ k + low k c
      let lam := fun f : Polynomial F =>
        if h : ∃ (p : Polynomial F) (e : ℕ),
            p.Monic ∧ Irreducible p ∧ 0 < e ∧ f = p ^ e
        then ((Classical.choose h).natDegree : ℝ) else 0
      let δ := (1 : ℝ) / 2 - Real.logb q (352 * Real.exp 1)
      ∃ B : ℝ, 0 < B ∧
        ∀ (n j : ℕ) (g a : Polynomial F), 2 ≤ j → j ≤ 5 * n / 6 →
          g.Monic → g.natDegree = j → Squarefree g → IsCoprime a g →
          let φ : ℝ := ((Finset.univ : Finset (Fin j → F)).filter
            (fun c => IsCoprime (low j c) g)).card
          |(∑ c : Fin n → F, if g ∣ mon n c - a then lam (mon n c) else 0) -
            q ^ n / φ| ≤ B * q ^ (((n - j : ℕ) : ℝ) * (1 - δ)))

theorem officialLiteral_to_two (h : OfficialPublishedLiteral) : OfficialTwoDegreeAP := h

theorem target_of_published_literal (h : OfficialPublishedLiteral) : PolynomialGoldbach.Target :=
  target_of_official_two (officialLiteral_to_two h)



end AstraSOfficialFineShort

end
end
end
