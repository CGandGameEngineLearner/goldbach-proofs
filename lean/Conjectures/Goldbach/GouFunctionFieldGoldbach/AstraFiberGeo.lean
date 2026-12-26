import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.RestrictScalarsLowerStar
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAmplitude
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLinePt
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.GlobalSections
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.BaseChangeSquare
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekComposition
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraClosedSES

private noncomputable abbrev gouGuard_AstraFiberGeo_map_ne_zero := @map_ne_zero

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCoeff
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraGWX
noncomputable section
universe u

section RestrictScalars

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ') {X Y : Scheme.{u}}
  (f : X ⟶ Y)



set_option maxHeartbeats 1400000 in
noncomputable def restrictScalarsRightDerivedLowerStarSingleIso
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ')) :
    (Sheaf.restrictScalars Y.smallEtaleTopology φ).mapDerivedCategory.obj
        ((R((f)_*[ModuleCat.{u + 1} Λ'])).obj ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      (R((f)_*[ModuleCat.{u + 1} Λ])).obj ((DerivedCategory.singleFunctor _ 0).obj
        ((Sheaf.restrictScalars X.smallEtaleTopology φ).obj M)) :=
  (Sheaf.restrictScalars Y.smallEtaleTopology φ).mapDerivedCategory.mapIso
      ((((f)_*[ModuleCat.{u + 1} Λ']).rightDerivedFunctorPlusCompatibility.app
        ((DerivedCategory.Plus.singleFunctor _ 0).obj M)).symm) ≪≫
    ((Sheaf.restrictScalars Y.smallEtaleTopology φ).mapDerivedCategoryPlusCompatibility.app
      _).symm ≪≫
    DerivedCategory.Plus.ι.mapIso
      (asIso ((rightDerivedLowerStarRestrictScalars φ f).app _) ≪≫
        ((f)_*[ModuleCat.{u + 1} Λ]).rightDerivedFunctorPlus.mapIso
          (((Sheaf.restrictScalars X.smallEtaleTopology φ).mapDerivedCategoryPlusSingleFunctor
            0).app M)) ≪≫
    ((f)_*[ModuleCat.{u + 1} Λ]).rightDerivedFunctorPlusCompatibility.app _

end RestrictScalars
section
variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (ρ : Λ →+* Λ')


set_option maxHeartbeats 1400000 in
noncomputable def openImmersionLowerShriekRestrictScalarsIso {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] :
    Sheaf.restrictScalars U.smallEtaleTopology ρ ⋙ (j)_!open[ModuleCat.{u + 1} Λ] ≅
      (j)_!open[ModuleCat.{u + 1} Λ'] ⋙ Sheaf.restrictScalars X.smallEtaleTopology ρ :=
  (conjugateIsoEquiv
    ((openImmersionLowerShriekAdjunction _ j).comp (Sheaf.restrictCoextendScalarsAdj _ ρ))
    ((Sheaf.restrictCoextendScalarsAdj _ ρ).comp
      (openImmersionLowerShriekAdjunction _ j))).symm (Iso.refl _)
end
variable {Λ Λ' : Type (u+1)} [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ') {X Y : Scheme.{u}}
  (f : X ⟶ Y) [HasCompactification f]
set_option maxHeartbeats 1400000 in
def restrictShriek
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{u+1} Λ')) :
    (Sheaf.restrictScalars Y.smallEtaleTopology φ).mapDerivedCategory.obj
      (R(f)_![ModuleCat.{u+1} Λ'].obj ((sing Λ' X).obj M)) ≅
      R(f)_![ModuleCat.{u+1} Λ].obj ((sing Λ X).obj
        ((Sheaf.restrictScalars X.smallEtaleTopology φ).obj M)) := by
  let c := HasCompactification.compactification f
  let G := (Sheaf.restrictScalars Y.smallEtaleTopology φ).mapDerivedCategory
  let U := (c.i)_!open[ModuleCat.{u+1} Λ']
  let V := (c.i)_!open[ModuleCat.{u+1} Λ]
  let R := R((c.g)_*[ModuleCat.{u+1} Λ])
  exact G.mapIso (R((c.g)_*[ModuleCat.{u+1} Λ']).mapIso ((U.mapDerivedCategorySingleFunctor 0).app M)) ≪≫
    restrictScalarsRightDerivedLowerStarSingleIso φ c.g (U.obj M) ≪≫
    R.mapIso ((sing Λ _).mapIso ((openImmersionLowerShriekRestrictScalarsIso φ c.i).app M).symm ≪≫
      ((V.mapDerivedCategorySingleFunctor 0).app _).symm)

end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraRestrict
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX GouGWXOnePointSheafComplex
namespace AstraGWX
noncomputable section

variable {Λ Λ' : Type 1} [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ') {X Y : Scheme}
  (f : X ⟶ Y) [HasCompactification f]
set_option maxHeartbeats 2000000 in
def resH (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ')) (q : ℤ) :
    (Sheaf.restrictScalars Y.smallEtaleTopology φ).obj
      ((astraH (ModuleCat.{1} Λ') f q).obj M) ≅
    (astraH (ModuleCat.{1} Λ) f q).obj ((Sheaf.restrictScalars X.smallEtaleTopology φ).obj M) :=
  ((Sheaf.restrictScalars Y.smallEtaleTopology φ).mapDerivedCategoryHomologyFunctorIso q).app _ ≪≫
  (DerivedCategory.homologyFunctor _ q).mapIso (restrictShriek φ f M)

set_option maxHeartbeats 2000000 in
lemma resConstant (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ')) (q : ℤ)
    (h : Sheaf.IsConstant Y.smallEtaleTopology ((astraH (ModuleCat.{1} Λ') f q).obj M)) :
    Sheaf.IsConstant Y.smallEtaleTopology ((astraH (ModuleCat.{1} Λ) f q).obj
      ((Sheaf.restrictScalars X.smallEtaleTopology φ).obj M)) := by
  obtain ⟨N,⟨e⟩⟩ := h.mem_essImage
  have : Y.smallEtaleTopology.PreservesSheafification (ModuleCat.restrictScalars.{1} φ) :=
    Sheaf.preservesSheafification_of_adjunction _ (ModuleCat.restrictCoextendScalarsAdj.{1,1,1} φ)
  exact ⟨_,⟨((constantCommuteCompose Y.smallEtaleTopology
    (ModuleCat.restrictScalars.{1} φ)).app N).symm ≪≫
    (Sheaf.restrictScalars Y.smallEtaleTopology φ).mapIso e ≪≫ resH φ f M q⟩⟩

set_option maxHeartbeats 2000000 in
lemma vanH1 (k : Type) [Field k] [IsAlgClosed k] (r : ℕ) (R : Type 1) [CommRing R] [Finite R]
    {n : ℕ} (hn : (n:k) ≠ 0) (hR : (n:R) = 0)
    (F : Sheaf (AstraHermite.aff k (Fin r)).smallEtaleTopology (ModuleCat.{1} R))
    (hf : Sheaf.IsConstant (AstraHermite.aff k (Fin r)).smallEtaleTopology F) :
    Subsingleton (Sheaf.H ((astraForget R (AstraHermite.aff k (Fin r))).obj F) 1) := by
  obtain ⟨M, ⟨e⟩⟩ := hf.mem_essImage
  let G := forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1}
  have hadj := ModuleCat.forget₂CoinduceAdj.{1} R
  have : PreservesLimitsOfSize.{0,1} (ModuleCat.coinduce.{1} R) := hadj.rightAdjoint_preservesLimits
  have : (AstraHermite.aff k (Fin r)).smallEtaleTopology.HasSheafCompose (ModuleCat.coinduce.{1} R) :=
    hasSheafCompose_of_preservesLimitsOfSize _
  have : (AstraHermite.aff k (Fin r)).smallEtaleTopology.PreservesSheafification G :=
    Sheaf.preservesSheafification_of_adjunction _ hadj
  let i := (astraForget R (AstraHermite.aff k (Fin r))).mapIso e.symm ≪≫
    (constantCommuteCompose (AstraHermite.aff k (Fin r)).smallEtaleTopology G).app M
  exact @Equiv.subsingleton _ _ ((Sheaf.functorH _ 1).mapIso i).addCommGroupIsoToAddEquiv.toEquiv
    (AstraKummer.allH1 k r R M hn hR)


end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDouble
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX GouGWXOnePointSheafComplex Polynomial
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r K : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)

variable (R : Type 1) [CommRing R] [Finite R] (φ : R →+* Λ₂.{0})
set_option maxHeartbeats 2200000 in
def mod2Base := (Sheaf.restrictScalars ((W (L,r) a b D hs hb hdeg hD) : Scheme).smallEtaleTopology φ).obj (𝟙_ _)
set_option maxHeartbeats 2200000 in
theorem constantDoubleTower (hK : 2*(K+2) ≤ L)
    (hn : (2:k) ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    {n : ℕ} (hnk : (n:k) ≠ 0) (hnR : (n:R) = 0)
    (E : ℕ → Sheaf ((W (L,r) a b D hs hb hdeg hD) : Scheme).smallEtaleTopology (ModuleCat.{1} R))
    (N : ℕ)
    (inc : ∀ m, m < N → (E m ⟶ E (m+1)))
    (red : ∀ m, m < N → (E (m+1) ⟶ E 0))
    (zero : ∀ m (h : m < N), inc m h ≫ red m h = 0)
    (ses : ∀ m (h : m < N), (ShortComplex.mk _ _ (zero m h)).ShortExact)
    (base : let M := mod2Base k L r a b D hs hb hdeg hD R φ
      Nonempty (M ≅ E 0) ∨ ∃ (i : M ⟶ E 0) (p : E 0 ⟶ M) (z : i ≫ p = 0),
        (ShortComplex.mk _ _ z).ShortExact) :
    ∀ m ≤ N, ∀ q : ℤ, 2*(L:ℤ)-(K+1:ℕ)+2 ≤ q → Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((astraH (ModuleCat.{1} R) (pV k L r) q).obj ((((W (L,r) a b D hs hb hdeg hD)).ι)_!open[(ModuleCat.{1} R)].obj (E m))) := by
  let J := (((W (L,r) a b D hs hb hdeg hD)).ι)_!open[(ModuleCat.{1} R)]
  let M := mod2Base k L r a b D hs hb hdeg hD R φ
  let t : ℤ := 2*(L:ℤ)-(K+1:ℕ)
  have h1 := vanH1 k r R hnk hnR
  have hc (q : ℤ) (hq : t ≤ q) : Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((astraH (ModuleCat.{1} R) (pV k L r) q).obj (J.obj M)) := by
    obtain ⟨A,⟨e⟩⟩ := (resConstant φ (pV k L r) _ q
      (realW k L r K a b D hs hb hdeg hD hK hn hcop q hq)).mem_essImage
    exact ⟨A,⟨e ≪≫ (astraH (ModuleCat.{1} R) (pV k L r) q).mapIso
      ((openImmersionLowerShriekRestrictScalarsIso φ ((W (L,r) a b D hs hb hdeg hD)).ι).app (𝟙_ _)).symm⟩⟩
  have h0 (q : ℤ) (hq : t+1 ≤ q) : Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((astraH (ModuleCat.{1} R) (pV k L r) q).obj (J.obj (E 0))) := by
    rcases base with ⟨e⟩ | ⟨i,p,z,h⟩
    · obtain ⟨A,⟨u⟩⟩ := (hc q (by omega)).mem_essImage
      exact ⟨A,⟨u ≪≫ (astraH (ModuleCat.{1} R) (pV k L r) q).mapIso (J.mapIso (Classical.choice e))⟩⟩
    · exact (astraCenter (ModuleCat.{1} R) (pV k L r) (h.map_of_exact J) q).center
        (closedEtale _ R h1) (hc (q-1) (by omega)) (hc q (by omega))
        (hc q (by omega)) (hc (q+1) (by omega))
  have h := constantTower R (pV k L r) (fun m => J.obj (E m)) N (t+1) h1
    (fun m h => J.map (inc m h)) (fun m h => J.map (red m h))
    (fun m h => ((ShortComplex.mk _ _ (zero m h)).map J).zero)
    (fun m h => (ses m h).map_of_exact J) h0
  intro m hm q hq
  exact h m hm q (by dsimp [t]; omega)

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPowerImage
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX GouGWXOnePointSheafComplex Polynomial
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r K : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)

open AstraPower
variable (N : ℕ)

set_option maxHeartbeats 2200000 in
theorem powerImage (hK : 2*(K+2) ≤ L)
    (hn : (2:k) ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (H : ModuleCat.{1} (R N) ⥤ Sheaf ((W (L,r) a b D hs hb hdeg hD) : Scheme).smallEtaleTopology (ModuleCat.{1} (R N)))
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] [H.Additive]
    (base : let M := mod2Base k L r a b D hs hb hdeg hD (R N) (φ N)
      Nonempty (M ≅ H.obj (B N)) ∨ ∃ (i : M ⟶ H.obj (B N)) (p : H.obj (B N) ⟶ M)
        (z : i ≫ p = 0), (ShortComplex.mk _ _ z).ShortExact)
    (q : ℤ) (hq : 2*(L:ℤ)-(K+1:ℕ)+2 ≤ q) :
    Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((astraH (ModuleCat.{1} (R N)) (pV k L r) q).obj
       ((((W (L,r) a b D hs hb hdeg hD)).ι)_!open[ModuleCat.{1} (R N)].obj (H.obj (ModuleCat.of (R N) (R N))))) := by
  let e := H.mapIso (baseIso N)
  have hn' : ((2^(N+1):ℕ):k) ≠ 0 := by push_cast; exact pow_ne_zero _ hn
  have h := constantDoubleTower k L r K a b D hs hb hdeg hD (R N) (φ N) hK hn hcop
    hn' (CharP.cast_eq_zero (R N) (2^(N+1))) (fun m => H.obj (E (R N) m)) N
    (fun m _ => H.map (inc (R N) m)) (fun m _ => H.map (red (R N) m))
    (fun m _ => ((ShortComplex.mk _ _ (comp (R N) m)).map H).zero)
    (fun m hm => (seq (R N) N gen m hm).map_of_exact H)
  have hb' : let M := mod2Base k L r a b D hs hb hdeg hD (R N) (φ N)
             Nonempty (M ≅ H.obj (E (R N) 0)) ∨ ∃ (i : M ⟶ H.obj (E (R N) 0))
               (p : H.obj (E (R N) 0) ⟶ M) (z : i ≫ p = 0), (ShortComplex.mk _ _ z).ShortExact := by
    rcases base with h₀ | ⟨i,p,z,hses⟩
    · exact Or.inl ⟨Classical.choice h₀ ≪≫ e⟩
    · have z' : (i ≫ e.hom) ≫ (e.inv ≫ p) = 0 := by simp [z]
      refine Or.inr ⟨_,_,z',ShortComplex.shortExact_of_iso ?_ hses⟩
      exact ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by simp) (by simp)
  obtain ⟨U,⟨u⟩⟩ := (h hb' N le_rfl q hq).mem_essImage
  exact ⟨U,⟨u ≪≫ (astraH (ModuleCat.{1} (R N)) (pV k L r) q).mapIso
    ((((W (L,r) a b D hs hb hdeg hD)).ι)_!open[ModuleCat.{1} (R N)].mapIso (H.mapIso (finalIso N)))⟩⟩

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraRealPower
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX GouGWXOnePointSheafComplex Polynomial
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r K : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)

open AstraPower
variable (N : ℕ)

set_option maxHeartbeats 2200000 in
def mod2iso (X : Scheme) :
    (Sheaf.restrictScalars X.smallEtaleTopology (φ N)).obj (𝟙_ _) ≅
    CF (R N) X (B N) := by
  have : X.smallEtaleTopology.PreservesSheafification (ModuleCat.restrictScalars.{1} (φ N)) :=
    Sheaf.preservesSheafification_of_adjunction _ (ModuleCat.restrictCoextendScalarsAdj.{1,1,1} (φ N))
  exact (Sheaf.restrictScalars X.smallEtaleTopology (φ N)).mapIso (unitConst Λ₂.{0} X) ≪≫
    (constantCommuteCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{1} (φ N))).app _
set_option maxHeartbeats 2200000 in
theorem basePower (hK : 2*(K+2) ≤ L)
    (hn : (2:k) ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (q : ℤ) (hq : 2*(L:ℤ)-(K+1:ℕ)+2 ≤ q) :
    Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((astraH (ModuleCat.{1} (R N)) (pV k L r) q).obj
       ((((W (L,r) a b D hs hb hdeg hD)).ι)_!open[ModuleCat.{1} (R N)].obj (𝟙_ _))) := by
  let H := constantSheaf ((W (L,r) a b D hs hb hdeg hD) : Scheme).smallEtaleTopology (ModuleCat.{1} (R N))
  have : PreservesFiniteLimits H := comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have : PreservesFiniteColimits H := comp_preservesFiniteColimits (Functor.const _) (presheafToSheaf _ _)
  obtain ⟨M,⟨e⟩⟩ := (powerImage k L r K a b D hs hb hdeg hD N hK hn hcop H
    (Or.inl ⟨mod2iso N _⟩) q hq).mem_essImage
  exact ⟨M,⟨e ≪≫ (astraH (ModuleCat.{1} (R N)) (pV k L r) q).mapIso
    ((((W (L,r) a b D hs hb hdeg hD)).ι)_!open[ModuleCat.{1} (R N)].mapIso (unitConst (R N) _).symm)⟩⟩
set_option maxHeartbeats 2200000 in
theorem coverPower (hK : 2*(K+2) ≤ L)
    (hn : (2:k) ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    {U : Scheme} (f : U ⟶ ((W (L,r) a b D hs hb hdeg hD) : Scheme)) [IsFinite f]
    (i : 𝟙_ _ ⟶ (f)_*[A₂.{0}].obj (𝟙_ _))
    (p : (f)_*[A₂.{0}].obj (𝟙_ _) ⟶ 𝟙_ _) (z : i ≫ p = 0)
    (hx : (ShortComplex.mk _ _ z).ShortExact)
    (q : ℤ) (hq : 2*(L:ℤ)-(K+1:ℕ)+2 ≤ q) :
    Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((astraH (ModuleCat.{1} (R N)) (pV k L r) q).obj
       ((((W (L,r) a b D hs hb hdeg hD)).ι)_!open[ModuleCat.{1} (R N)].obj ((f)_*[ModuleCat.{1} (R N)].obj (𝟙_ _)))) := by
  let C := constantSheaf U.smallEtaleTopology (ModuleCat.{1} (R N))
  have : PreservesFiniteLimits C := comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have : PreservesFiniteColimits C := comp_preservesFiniteColimits (Functor.const _) (presheafToSheaf _ _)
  let P := (f)_*[ModuleCat.{1} (R N)]
  let H := C ⋙ P
  let G := Sheaf.restrictScalars ((W (L,r) a b D hs hb hdeg hD) : Scheme).smallEtaleTopology (φ N)
  let E : G.obj ((f)_*[A₂.{0}].obj (𝟙_ _)) ≅ H.obj (B N) :=
    (Etale.lowerStarCompRestrictScalarsIso (φ N) f).app _ ≪≫ P.mapIso (mod2iso N U)
  have z' : (G.map i ≫ E.hom) ≫ (E.inv ≫ G.map p) = 0 := by simp [← G.map_comp,z]
  have h' : (ShortComplex.mk _ _ z').ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ (hx.map_of_exact G)
    exact ShortComplex.isoMk (Iso.refl _) E (Iso.refl _) (by simp) (by simp)
  obtain ⟨M,⟨e⟩⟩ := (powerImage k L r K a b D hs hb hdeg hD N hK hn hcop H
    (Or.inr ⟨_,_,z',h'⟩) q hq).mem_essImage
  exact ⟨M,⟨e ≪≫ (astraH (ModuleCat.{1} (R N)) (pV k L r) q).mapIso
    ((((W (L,r) a b D hs hb hdeg hD)).ι)_!open[ModuleCat.{1} (R N)].mapIso (P.mapIso (unitConst (R N) U).symm))⟩⟩


end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraC12RealPower
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPointOnly
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AstraGWX
open scoped AlgebraicGeometry.Etale MonoidalCategory CategoryTheory.Functor
namespace AstraHermite
noncomputable section
variable (k : Type) [Field k] (Λ : Type 1) [CommRing Λ] [Finite Λ]
variable [IsAlgClosed k]
def pointAny {X : Scheme} (f : X ⟶ Spec (.of k)) [HasCompactification f]
    (q : ℤ) (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) :
    H_c(f)[(ModuleCat.{1} Λ)](q).obj ((sing Λ X).obj M) ≅
      (Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} Λ)).obj
        ((astraH (ModuleCat.{1} Λ) f q).obj M) := by
  let J := (Spec (.of k)).smallEtaleTopology
  let G := Sheaf.Γ J (ModuleCat.{1} Λ)
  let E := (constantSheaf J (ModuleCat.{1} Λ)).asEquivalence
  have : PreservesFiniteColimits G := preservesFiniteColimits_of_natIso
    (E.toAdjunction.rightAdjointUniq (constantSheafΓAdj J (ModuleCat.{1} Λ)))
  let T := R(f)_![(ModuleCat.{1} Λ)].obj ((sing Λ X).obj M)
  exact (DerivedCategory.homologyFunctor _ q).mapIso ((Functor.rightDerivedFunctorIsoMapDerivedCategory G).app T) ≪≫
    ((G.mapDerivedCategoryHomologyFunctorIso q).app T).symm


end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAny
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open Polynomial AstraGWX GouGWXOnePointSheafComplex
open scoped AlgebraicGeometry.Etale MonoidalCategory CategoryTheory.Functor
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] (L r : ℕ)
variable (Λ : Type 1) [CommRing Λ] [Finite Λ]
set_option maxHeartbeats 2000000 in
def zeroAny (O : (aff k (Fin L ⊕ Fin r)).Opens) (F₀ : Sheaf (O : Scheme).smallEtaleTopology (ModuleCat.{1} Λ)) (q : ℤ) :
    (origin k r)^*[(ModuleCat.{1} Λ)].obj ((astraH (ModuleCat.{1} Λ) (pV k L r) q).obj
      ((O.ι)_!open[(ModuleCat.{1} Λ)].obj F₀)) ≅
      (astraH (ModuleCat.{1} Λ) (aC k (Fin L)) q).obj
        (((zeroMap k L r ⁻¹ᵁ O).ι)_!open[(ModuleCat.{1} Λ)].obj ((zeroMap k L r ∣_ O)^*[(ModuleCat.{1} Λ)].obj F₀)) := by
  let A := (ModuleCat.{1} Λ)
  let z := zeroMap k L r
  let s := isPullback_morphismRestrict z O
  have := Etale.isIso_openImmersionLowerShriekBaseChangeMap A s
  let t := (asIso (Etale.openImmersionLowerShriekBaseChangeMap A s.toCommSq)).app F₀
  let e := (AstraGWX.fiberNat Λ (zeroSquare k L r) q).some
  exact e.app ((O.ι)_!open[A].obj F₀) ≪≫ (astraH A (aC k (Fin L)) q).mapIso t.symm


end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCover
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX GouGWXOnePointSheafComplex Polynomial
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r K : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)

open AstraPower
variable (N : ℕ)

set_option maxHeartbeats 2200000 in
theorem doublePower (hK : 2*(K+2) ≤ L)
    (hn : (2:k) ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    {U : Scheme} (f : U ⟶ ((W (L,r) a b D hs hb hdeg hD) : Scheme)) [IsFinite f]
 (g : U ⟶ U) [IsFinite g]
    (hg : g ≫ f = f)
    (hsq : g ≫ g = 𝟙 _)
    (hne : ∀ x : ((W (L,r) a b D hs hb hdeg hD) : Scheme), Nonempty (Scheme.Hom.GeometricFiber f (((W (L,r) a b D hs hb hdeg hD) : Scheme).algClosurePoint x)))
    (htrans : ∀ (x : ((W (L,r) a b D hs hb hdeg hD) : Scheme)) (u v : Scheme.Hom.GeometricFiber f (((W (L,r) a b D hs hb hdeg hD) : Scheme).algClosurePoint x)),
      v = u ∨ v.1 = u.1 ≫ g)
    (hfree : ∀ (x : ((W (L,r) a b D hs hb hdeg hD) : Scheme)) (u : Scheme.Hom.GeometricFiber f (((W (L,r) a b D hs hb hdeg hD) : Scheme).algClosurePoint x)), u.1 ≠ u.1 ≫ g)
    (q : ℤ) (hq : 2*(L:ℤ)-(K+1:ℕ)+2 ≤ q) :
    Sheaf.IsConstant (aff k (Fin r)).smallEtaleTopology
      ((astraH (ModuleCat.{1} (R N)) (pV k L r) q).obj
       ((((W (L,r) a b D hs hb hdeg hD)).ι)_!open[ModuleCat.{1} (R N)].obj ((f)_*[ModuleCat.{1} (R N)].obj (𝟙_ _)))) := by
  obtain ⟨tr,h,hx⟩ := AstraTrace.doubleSES f g hg hsq hne htrans hfree
  exact coverPower k L r K a b D hs hb hdeg hD N hK hn hcop f _ tr h hx q hq

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraC12Cover
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBottom
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale AstraGWX
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
namespace AstraDeform
noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (R : DerivedCategory C ⥤ DerivedCategory D) [R.CommShift ℤ] [R.IsTriangulated]


set_option maxHeartbeats 1150000 in
theorem lowest (ge : ∀ (K : DerivedCategory C) (m : ℤ), K.IsGE m → (R.obj K).IsGE m)
    (K : DerivedCategory C) (m : ℤ) (hm : K.IsGE m)
    (hz : IsZero (((DerivedCategory.homologyFunctor) D m).obj (R.obj K))) :
    IsZero (((DerivedCategory.homologyFunctor) D 0).obj (R.obj (((DerivedCategory.singleFunctor) C 0).obj (((DerivedCategory.homologyFunctor) C m).obj K)))) := by
  let t := DerivedCategory.TStructure.t (C := C)
  let T := (t.triangleLTGE (m+1)).obj K
  have hT : T ∈ distTriang _ := t.triangleLTGE_distinguished _ K
  have hRT := R.map_distinguished T hT
  have : T.obj₁.IsLE m := t.isLE_of_le _ (m+1-1) m (by omega)
  have : T.obj₁.IsGE m := (inferInstance : ((t.truncLT (m+1)).obj K).IsGE m)
  obtain ⟨A,⟨e⟩⟩ := T.obj₁.exists_iso_singleFunctor_obj_of_isGE_of_isLE m
  have : IsIso (((DerivedCategory.homologyFunctor) C m).map T.mor₁) := DerivedCategory.isIso_homologyFunctor_map_truncLTι_app K (m+1) m (by omega)
  let em := asIso (((DerivedCategory.homologyFunctor) C m).map T.mor₁)
  let eA : A ≅ ((DerivedCategory.homologyFunctor) C m).obj K := ((DerivedCategory.singleFunctorCompHomologyFunctorIso C m).app A).symm ≪≫
    ((DerivedCategory.homologyFunctor) C m).mapIso e.symm ≪≫ em
  have := ge T.obj₃ (m+1) inferInstance
  have he := DerivedCategory.isZero_of_isGE (R.obj T.obj₃) (m+1) (m-1) (by omega)
  have : Mono (((DerivedCategory.homologyFunctor) D m).map (R.map T.mor₁)) :=
    (((DerivedCategory.homologyFunctor) D 0).homologySequence_mono_shift_map_mor₁_iff _ hRT (m-1) m (by omega)).2 (he.eq_of_src _ _)
  have z : IsZero (((DerivedCategory.homologyFunctor) D m).obj (R.obj T.obj₁)) := by
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono (((DerivedCategory.homologyFunctor) D m).map (R.map T.mor₁))).mp (hz.eq_of_tgt _ _)
  have i := ((DerivedCategory.homologyFunctor) D m).mapIso (R.mapIso (e ≪≫ ((DerivedCategory.singleFunctor) C m).mapIso eA)) ≪≫ AstraEdge.singleShift R _ m m
  rw [sub_self] at i
  exact z.of_iso i.symm
universe gouIAstraBottom0u gouIAstraBottom0v
noncomputable local instance (coeff : Type gouIAstraBottom0v) [Category.{gouIAstraBottom0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraBottom0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraBottom0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg
noncomputable local instance (coeff : Type gouIAstraBottom0v) [Category.{gouIAstraBottom0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraBottom0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraBottom0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance (coeff : Type gouIAstraBottom0v) [Category.{gouIAstraBottom0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraBottom0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraBottom0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).IsTriangulated :=
  astraRStarTriangulated coeff fg
noncomputable local instance (coeff : Type gouIAstraBottom0v) [Category.{gouIAstraBottom0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraBottom0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraBottom0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).IsTriangulated :=
  astraRShriekTriangulated coeff fg
variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [HasCompactification f] [HasCompactification g]

set_option maxHeartbeats 1150000 in
theorem geAll (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} Λ))) (n : ℤ) (hk : K.IsGE n) :
    (R(g)_![(ModuleCat.{1} Λ)].obj K).IsGE n := by
  let c := HasCompactification.compactification g
  have : (D((c.i)_!open[(ModuleCat.{1} Λ)]).obj K).IsGE n :=
    ((c.i)_!open[(ModuleCat.{1} Λ)]).isGE_mapDerivedCategory_obj K n
  exact isGE_rightDerivedLowerStar_obj Λ c.g _ n
set_option maxHeartbeats 1150000 in
theorem bottom [HasCompactification (f ≫ g)]
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) (m : ℤ)
    (h : ∀ i : ℤ, i < m → IsZero ((astraH (ModuleCat.{1} Λ) f i).obj M))
    (hz : IsZero ((astraH (ModuleCat.{1} Λ) (f ≫ g) m).obj M)) :
    IsZero ((astraH (ModuleCat.{1} Λ) g 0).obj ((astraH (ModuleCat.{1} Λ) f m).obj M)) := by
  obtain ⟨e⟩ := nonempty_iso_rightDerivedLowerShriek_comp Λ f g
  exact lowest (R(g)_![(ModuleCat.{1} Λ)]) (geAll Λ g) (R(f)_![(ModuleCat.{1} Λ)].obj ((sing Λ X).obj M)) m
    ((DerivedCategory.isGE_iff _ _).mpr h) (hz.of_iso (((DerivedCategory.homologyFunctor) _ m).mapIso (e.app _)).symm)

end
end AstraDeform


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBock
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open scoped CategoryTheory.Functor
namespace AstraOrient
noncomputable section
variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]

open DerivedCategory.HomologySequence
theorem bock (T : Triangle (DerivedCategory D)) (ht : T ∈ distTriang _)
    (lo : IsZero (((DerivedCategory.homologyFunctor) D 0).obj T.obj₃)) (hi : IsZero (((DerivedCategory.homologyFunctor) D 3).obj T.obj₁))
    (fin₁ : ∀ u : ((DerivedCategory.homologyFunctor) D 1).obj T.obj₁ ⟶ ((DerivedCategory.homologyFunctor) D 1).obj T.obj₂, Mono u → Epi u)
    (fin₂ : ∀ v : ((DerivedCategory.homologyFunctor) D 2).obj T.obj₂ ⟶ ((DerivedCategory.homologyFunctor) D 2).obj T.obj₃, Epi v → Mono v) :
    IsIso (δ T 1 2 rfl) := by
  have h₁ := fin₁ _ ((mono_homologyMap_mor₁_iff T ht 0 1 rfl).mpr (lo.eq_of_src _ _))
  have h₂ := fin₂ _ ((epi_homologyMap_mor₂_iff T ht 2 3 rfl).mpr (hi.eq_of_tgt _ _))
  have : Mono (δ T 1 2 rfl) := (exact₃ T ht 1 2 rfl).mono_g ((epi_homologyMap_mor₁_iff T ht 1).mp h₁)
  have : Epi (δ T 1 2 rfl) := (exact₁ T ht 1 2 rfl).epi_f ((mono_homologyMap_mor₂_iff T ht 2).mp h₂)
  exact isIso_of_mono_of_epi _

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientation
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open scoped CategoryTheory.Functor
namespace AstraOrient
noncomputable section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (R : DerivedCategory C ⥤ DerivedCategory D) [R.CommShift ℤ] [R.IsTriangulated]

open DerivedCategory.HomologySequence

set_option maxHeartbeats 700000 in
theorem move {K L : DerivedCategory C} (f : K ⟶ L) (a b c : ℤ) (h : a+b=c)
    (h₁ : IsIso (((DerivedCategory.homologyFunctor) D c).map (R.map f))) :
    IsIso (((DerivedCategory.homologyFunctor) D b).map (R.map (f⟦a⟧'))) := by
  let e := (Functor.isoWhiskerRight (R.commShiftIso a) ((DerivedCategory.homologyFunctor) D b)) ≪≫
    R.associator (shiftFunctor _ a) ((DerivedCategory.homologyFunctor) D b) ≪≫
    Functor.isoWhiskerLeft R (((DerivedCategory.homologyFunctor) D 0).shiftIso a b c h)
  exact (NatIso.isIso_map_iff e f).mpr h₁
set_option maxHeartbeats 700000 in
theorem boundary (T : Triangle (DerivedCategory C)) (n m : ℤ) (h : n+1=m)
    (hi : IsIso (δ (R.mapTriangle.obj T) n m h)) :
    IsIso (((DerivedCategory.homologyFunctor) D n).map (R.map T.mor₃)) := by
  let e := (((DerivedCategory.homologyFunctor) D n).mapIso ((R.commShiftIso 1).app T.obj₁)) ≪≫
    (((DerivedCategory.homologyFunctor) D 0).shiftIso 1 n m (by omega)).app (R.obj T.obj₁)
  have he : IsIso (((DerivedCategory.homologyFunctor) D n).map (R.map T.mor₃) ≫ e.hom) := by
    change IsIso (((DerivedCategory.homologyFunctor) D n).map (R.map T.mor₃ ≫ (R.commShiftIso 1).hom.app T.obj₁) ≫
      (((DerivedCategory.homologyFunctor) D 0).shiftIso 1 n m (by omega)).hom.app (R.obj T.obj₁)) at hi
    erw [Functor.map_comp,Category.assoc] at hi
    exact hi
  exact (isIso_comp_right_iff _ e.hom).mp he
set_option maxHeartbeats 700000 in
theorem normal {P J V E : DerivedCategory C} (a : J ⟶ V) (b : V ⟶ P) (c : P ⟶ J⟦(1:ℤ)⟧)
    (u : J ⟶ E) (v : E ⟶ J) (w : J ⟶ J⟦(1:ℤ)⟧)
    (hl : Triangle.mk a b c ∈ distTriang _) (hb : Triangle.mk u v w ∈ distTriang _)
    (hp : ∀ n, n ≠ 0 → IsZero (((DerivedCategory.homologyFunctor) D n).obj (R.obj P)))
    (hv : ∀ n, n ≠ 2 → IsZero (((DerivedCategory.homologyFunctor) D n).obj (R.obj V)))
    (fin₁ : ∀ f : ((DerivedCategory.homologyFunctor) D 1).obj (R.obj J) ⟶ ((DerivedCategory.homologyFunctor) D 1).obj (R.obj E), Mono f → Epi f)
    (fin₂ : ∀ f : ((DerivedCategory.homologyFunctor) D 2).obj (R.obj E) ⟶ ((DerivedCategory.homologyFunctor) D 2).obj (R.obj J), Epi f → Mono f) :
    IsIso (R.map (c ≫ (w ≫ a⟦(1:ℤ)⟧')⟦(1:ℤ)⟧')) := by
  let T := R.mapTriangle.obj (Triangle.mk a b c)
  have ht := R.map_distinguished _ hl
  have lo : IsZero (((DerivedCategory.homologyFunctor) D 0).obj (R.obj J)) :=
    (exact₁ T ht (-1) 0 rfl).isZero_X₂ ((hp _ (by decide)).eq_of_src _ _) ((hv _ (by decide)).eq_of_tgt _ _)
  have hi : IsZero (((DerivedCategory.homologyFunctor) D 3).obj (R.obj J)) :=
    (exact₁ T ht 2 3 rfl).isZero_X₂ ((hp _ (by decide)).eq_of_src _ _) ((hv _ (by decide)).eq_of_tgt _ _)
  have hc : IsIso (((DerivedCategory.homologyFunctor) D 0).map (R.map c)) := by
    apply boundary R (Triangle.mk a b c) 0 1 rfl
    have : Mono (δ T 0 1 rfl) := (exact₃ T ht 0 1 rfl).mono_g ((hv _ (by decide)).eq_of_src _ _)
    have : Epi (δ T 0 1 rfl) := (exact₁ T ht 0 1 rfl).epi_f ((hv _ (by decide)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi (δ T 0 1 rfl)
  have hw : IsIso (((DerivedCategory.homologyFunctor) D 1).map (R.map w)) := boundary R (Triangle.mk u v w) 1 2 rfl
    (bock _ (R.map_distinguished _ hb) lo hi fin₁ fin₂)
  have ha : IsIso (((DerivedCategory.homologyFunctor) D 2).map (R.map a)) := by
    have : Mono (((DerivedCategory.homologyFunctor) D 2).map T.mor₁) := (mono_homologyMap_mor₁_iff T ht 1 2 rfl).mpr ((hp _ (by decide)).eq_of_src _ _)
    have : Epi (((DerivedCategory.homologyFunctor) D 2).map T.mor₁) := (epi_homologyMap_mor₁_iff T ht 2).mpr ((hp _ (by decide)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi (((DerivedCategory.homologyFunctor) D 2).map T.mor₁)
  rw [DerivedCategory.isIso_iff]
  intro n
  by_cases hn : n = 0
  · subst n
    have := move R a 1 1 2 rfl ha
    have hwa := move R (w ≫ a⟦(1:ℤ)⟧') 1 0 1 rfl (by rw [R.map_comp,Functor.map_comp]; infer_instance)
    rw [R.map_comp,Functor.map_comp]
    infer_instance
  · let e (K : DerivedCategory C) (i : ℤ) := ((DerivedCategory.homologyFunctor) D i).mapIso ((R.commShiftIso 1).app K) ≪≫
      (((DerivedCategory.homologyFunctor) D 0).shiftIso 1 i (1+i) rfl).app (R.obj K)
    exact (hp n hn).isIso ((hv (1+(1+n)) (by omega)).of_iso (e _ n ≪≫ e V (1+n))) _

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraImage
section
section
open AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraGWX
noncomputable section

set_option maxHeartbeats 1400000 in
lemma im_zero {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
    {X Y : C} (m : X ⟶ Y) (hm : F.map m = 0) : IsZero (F.obj (image m)) := by
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (F.map (factorThruImage m))).mp
  apply (cancel_mono (F.map (image.ι m))).mp
  rw [Category.comp_id,comp_zero,zero_comp,← F.map_comp,image.fac,hm]
set_option maxHeartbeats 1400000 in
lemma map_im_zero {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) {X Y : C} (m : X ⟶ Y) (hm : IsZero (F.obj (image m))) : F.map m = 0 := by
  have e := hm.eq_of_src (F.map (image.ι m)) 0
  exact (congrArg F.map (image.fac m).symm).trans (by rw [F.map_comp,e,comp_zero])
variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {X : Scheme}

set_option maxHeartbeats 1400000 in
theorem mapZero {M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)} (m : M ⟶ M)
    (h : ∀ x : X, (X.algClosurePoint x)^*[(ModuleCat.{1} Λ)].map m = 0) : m = 0 := by
  have z : IsZero (image m) :=
    isZero_of_forall_isZero_upperStar_algClosurePoint Λ _ fun x =>
      im_zero (X.algClosurePoint x)^*[(ModuleCat.{1} Λ)] m (h x)
  exact map_im_zero (𝟭 _) m z
variable {k : Type} [Field k] [IsAffine X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [HasCompactification f]
set_option maxHeartbeats 1400000 in
theorem mapSupported {M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)} (m : M ⟶ M)
    (S : Set X) (d : ℕ)
    (hd : topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal
      (⟨closure S, isClosed_closure⟩ : TopologicalSpace.Closeds X)).subscheme ≤ (d : WithBot ℕ∞))
    (ho : ∀ x : X, x ∉ closure S → (X.algClosurePoint x)^*[(ModuleCat.{1} Λ)].map m = 0)
    (q : ℤ) (hq : 2*(d:ℤ) < q) : (astraH (ModuleCat.{1} Λ) f q).map m = 0 := by
  apply map_im_zero
  apply supportedZero Λ f _ S d hd _ q hq
  apply pullZero
  intro x
  let y := (Scheme.Opens.ι (X:=X) ⟨(closure S)ᶜ, isClosed_closure.isOpen_compl⟩) x
  have h : IsZero ((X.algClosurePoint y)^*[(ModuleCat.{1} Λ)].obj (image m)) :=
    im_zero _ m (ho y x.property)
  let z := (Scheme.pointSmallEtale (𝟙 (Spec (.of (AlgebraicClosure (X.residueField y)))))).sheafFiber (A:=ModuleCat.{1} Λ)
  exact (z.map_isZero h).of_iso
    ((GrothendieckTopology.Point.uliftSheafFiberIso _ (ModuleCat.{1} Λ)).app _ ≪≫
      ((sheafFiberPrecompIso (X.algClosurePoint y) (𝟙 _) (ModuleCat.{1} Λ)).app _ ) ≪≫
      ((upperStarCompSheafFiberIso (ModuleCat.{1} Λ) (X.algClosurePoint y) (𝟙 _)).app _).symm)

end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBranchSES
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open GouGWXOnePointD1FactorAndDescent GouGWXOnePointSheafComplex AstraTrace AstraGWX
open scoped AlgebraicGeometry.Etale MonoidalCategory
namespace AstraBranch
noncomputable section

variable {U I : Scheme} (f : U ⟶ I) [IsFinite f] (g : U ⟶ U) [IsFinite g]
    (hg : g ≫ f = f)
    (hs : g ≫ g = 𝟙 _)
    (hne : ∀ x : I, Nonempty (Scheme.Hom.GeometricFiber f (I.algClosurePoint x)))
    (htrans : ∀ (x : I) (u v : Scheme.Hom.GeometricFiber f (I.algClosurePoint x)),
      v = u ∨ v.1 = u.1 ≫ g)
set_option maxHeartbeats 1400000 in
abbrev stalk (x : I) := ((I.uliftPointSmallEtale x).sheafFiber (A := A))
include hne in
set_option maxHeartbeats 1400000 in
lemma epiAt (tr : (f)_*[A].obj (𝟙_ _) ⟶ 𝟙_ _) (ht : tr ≫ ε f = d f g hg) (x : I)
    (hfree : ∀ u : Scheme.Hom.GeometricFiber f (I.algClosurePoint x), u.1 ≠ u.1 ≫ g) :
    Epi ((stalk x).map tr) := by
  classical
  let y := I.algClosurePoint x
  obtain ⟨u⟩ := hne x
  let v : Scheme.Hom.GeometricFiber f y := ⟨u.1 ≫ g, by rw [Category.assoc,hg,u.2]⟩
  have huv : u ≠ v := fun e => hfree u (congrArg Subtype.val e)
  let F := (pointSmallEtale y).sheafFiber (A := A)
  let P := fun z : Scheme.Hom.GeometricFiber f y => (pointSmallEtale z.1).sheafFiber.obj (𝟙_ _ : Sheaf U.smallEtaleTopology A)
  let e := Etale.stalkIsoPi A f y (𝟙_ _)
  let a := Pi.ι P u ≫ e.inv
  let b := fun z => Etale.stalkRestrict A f y z (𝟙_ _)
  have ab (z) : a ≫ b z = Pi.ι P u ≫ Pi.π P z := by
    have he : e.hom ≫ Pi.π P z = b z := by simp [e,P,b]
    rw [← he, ← Category.assoc, show a ≫ e.hom = Pi.ι P u by simp [a]]
  let θ := F.map (ε f) ≫ b u
  have : IsIso θ := GouGWXOnePointD1FactorAndDescent.isIso_stalk_ε_comp_stalkRestrict f y u
  have hzero : a ≫ F.map (τ f g hg) ≫ b u = 0 := by
    have hh := Etale.sheafFiber_map_lowerStarConstantSheafEndOfOver_stalkRestrict
      (Λ := Λ₂.{0}) f g hg y u
    change F.map (τ f g hg) ≫ b u = b v ≫ _ at hh
    rw [hh, ← Category.assoc, ab, Pi.ι_π_of_ne P huv, Limits.zero_comp]
  have hh : a ≫ F.map tr ≫ θ = 𝟙 _ := by
    dsimp only [θ]
    rw [← Category.assoc (F.map tr), ← F.map_comp, ht]
    let α₁ := (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft
      (𝟙 (((f)_*[A].obj (𝟙_ _)).obj))
    let α₂ := (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft (τ f g hg).hom
    have hwhisk : (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft (d f g hg).hom =
        α₁ - α₂ := by ext j; rfl
    have hcolim : colimMap (α₁ - α₂) = colimMap α₁ - colimMap α₂ :=
      colimit.hom_ext fun j ↦ by
        rw [Preadditive.comp_sub, ι_colimMap, ι_colimMap, ι_colimMap]
        exact Preadditive.sub_comp _ _ _
    have h1 : colimMap α₁ = 𝟙 _ := colimit.hom_ext fun j ↦ by simp [α₁]
    have hadd : F.map (d f g hg) = 𝟙 _ - F.map (τ f g hg) :=
      ((congrArg colimMap hwhisk).trans hcolim).trans (by rw [h1]; rfl)
    rw [hadd, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
      hzero, sub_zero, ab, Pi.ι_π_eq_id]
  have : Epi (F.map tr) := by
    have hfac : a ≫ F.map tr = inv θ := by
      rw [← cancel_mono θ,Category.assoc,hh,IsIso.inv_hom_id]
    exact epi_of_epi_fac hfac
  let z := (pointSmallEtale y).uliftSheafFiberIso.{1} A
  have hepi : Epi ((pointSmallEtale y).sheafFiber.map tr) := by exact ‹Epi (F.map tr)›
  have hz : Epi (z.inv.app (𝟙_ (Sheaf I.smallEtaleTopology A))) := by infer_instance
  have hc : Epi (F.map tr ≫ z.inv.app (𝟙_ (Sheaf I.smallEtaleTopology A))) := by infer_instance
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ hc (z.inv.naturality tr).symm


variable {P X : Scheme} (b : P ⟶ X) [IsFinite b]
set_option maxHeartbeats 1400000 in
lemma epiUnitAt (x : X) (h : Subsingleton (Scheme.Hom.GeometricFiber b (X.algClosurePoint x))) :
    Epi ((stalk x).map (ε b)) := by
  classical
  let Λ := Λ₂.{0}
  let y := X.algClosurePoint x
  let F := (pointSmallEtale y).sheafFiber (A := A)
  let P' := fun z : Scheme.Hom.GeometricFiber b y =>
    (pointSmallEtale z.1).sheafFiber.obj (𝟙_ _ : Sheaf P.smallEtaleTopology A)
  let e := Etale.stalkIsoPi A b y (𝟙_ _)
  let d := F.map (Functor.LaxMonoidal.ε (b)_*[A])
  have := h
  have h : Epi (d ≫ e.hom) := by
    by_cases u : Nonempty (Scheme.Hom.GeometricFiber b y)
    · let t := u.some
      let a := Etale.stalkRestrict A b y t (𝟙_ _)
      have : IsIso (d ≫ a) := GouGWXOnePointD1FactorAndDescent.isIso_stalk_ε_comp_stalkRestrict b y t
      have hsplit : (Pi.π P' t ≫ inv (d ≫ a)) ≫ d ≫ e.hom = 𝟙 _ := by
        apply Pi.hom_ext
        intro v
        rw [Subsingleton.elim v t]
        have he : e.hom ≫ Pi.π P' t = a := by simp [e,P',a]
        change (_ ≫ d ≫ e.hom) ≫ Pi.π P' t = 𝟙 _ ≫ Pi.π P' t
        rw [Category.assoc,Category.assoc,Category.assoc d,he,IsIso.inv_hom_id,Category.comp_id,Category.id_comp]
      exact epi_of_epi_fac hsplit
    · have hz : IsZero (∏ᶜ P') := by
        rw [IsZero.iff_id_eq_zero]
        apply Pi.hom_ext
        intro v
        exact (u ⟨v⟩).elim
      exact ⟨fun g g' _ => hz.eq_of_src _ _⟩
  have hd : Epi d := (epi_comp_iff_of_isIso d e.hom).mp h
  let z := (pointSmallEtale y).uliftSheafFiberIso.{1} A
  let m := Functor.LaxMonoidal.ε (b)_*[A]
  have hc : Epi (F.map m ≫ z.inv.app ((b)_*[A].obj (𝟙_ _))) := by
    change Epi (d ≫ _)
    infer_instance
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ hc (z.inv.naturality m).symm

set_option maxHeartbeats 1400000 in
lemma monoUnitAt (x : X) (u : Scheme.Hom.GeometricFiber b (X.algClosurePoint x)) :
    Mono ((stalk x).map (ε b)) := by
  let y := X.algClosurePoint x
  let F := (pointSmallEtale y).sheafFiber (A := A)
  let a := Etale.stalkRestrict A b y u (𝟙_ _)
  have : IsIso (F.map (ε b) ≫ a) := GouGWXOnePointD1FactorAndDescent.isIso_stalk_ε_comp_stalkRestrict b y u
  have : Mono (F.map (ε b)) := mono_of_mono (F.map (ε b)) a
  let z := (pointSmallEtale y).uliftSheafFiberIso.{1} A
  have hc : Mono (z.hom.app (𝟙_ _) ≫ F.map (ε b)) := by infer_instance
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hc (z.hom.naturality (ε b))
set_option maxHeartbeats 1400000 in
lemma zeroAt (x : X) (h : x ∉ Set.range b.base) :
    IsZero ((stalk x).obj ((b)_*[A].obj (𝟙_ _))) := by
  let y := X.algClosurePoint x
  let z := (pointSmallEtale y).uliftSheafFiberIso.{1} A
  let e := Etale.stalkIsoPi A b y (𝟙_ _)
  refine IsZero.of_iso ?_ (z.app _ ≪≫ e)
  rw [IsZero.iff_id_eq_zero]
  apply Pi.hom_ext
  intro u
  exfalso
  let p : Spec (.of (AlgebraicClosure (X.residueField x))) := IsLocalRing.closedPoint _
  apply h
  exact ⟨u.1 p,(congrArg (fun w : Spec (.of (AlgebraicClosure (X.residueField x))) ⟶ X => w p) u.2).trans (X.algClosurePoint_base x p)⟩




end
end AstraBranch
end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open GouGWXOnePointD1FactorAndDescent GouGWXOnePointSheafComplex AstraTrace AstraGWX
open scoped AlgebraicGeometry.Etale MonoidalCategory
namespace AstraBranch
noncomputable section

variable {U I : Scheme} (f : U ⟶ I) [IsFinite f] (g : U ⟶ U) [IsFinite g]
    (hg : g ≫ f = f)
    (hs : g ≫ g = 𝟙 _)
    (hne : ∀ x : I, Nonempty (Scheme.Hom.GeometricFiber f (I.algClosurePoint x)))
    (htrans : ∀ (x : I) (u v : Scheme.Hom.GeometricFiber f (I.algClosurePoint x)),
      v = u ∨ v.1 = u.1 ≫ g)
variable {P : Scheme} (b : P ⟶ I) [IsFinite b]
    (hsingle : ∀ x : I, x ∈ Set.range b.base → Subsingleton (Scheme.Hom.GeometricFiber f (I.algClosurePoint x)))
    (hfree : ∀ (x : I), x ∉ Set.range b.base →
      ∀ u : Scheme.Hom.GeometricFiber f (I.algClosurePoint x), u.1 ≠ u.1 ≫ g)
include hsingle in
set_option maxHeartbeats 1400000 in
lemma traceZero (tr : (f)_*[A].obj (𝟙_ _) ⟶ 𝟙_ _) (h : ε f ≫ tr = 0) : tr ≫ ε b = 0 := by
  refine map_im_zero (𝟭 _) (tr ≫ ε b) ?_
  refine isZero_of_isZero_uliftSheafFiber _ fun x => im_zero (stalk x) _ ?_
  by_cases hx : x ∈ Set.range b.base
  · have := epiUnitAt f x (hsingle x hx)
    rw [← cancel_epi ((stalk x).map (ε f)),← Functor.map_comp,← Category.assoc,h,
      zero_comp,Functor.map_zero,comp_zero]
  · exact (zeroAt b x hx).eq_of_tgt _ _
include hne hg hfree in
set_option maxHeartbeats 1400000 in
lemma traceEpi (tr : (f)_*[A].obj (𝟙_ _) ⟶ 𝟙_ _) (ht : tr ≫ ε f = d f g hg)
    (h : tr ≫ ε b = 0) : Epi (kernel.lift _ tr h) := by
  apply epi_of_epi_uliftSheafFiber
  intro x
  let F := stalk x
  let i := kernel.ι (ε b)
  let l := kernel.lift (ε b) tr h
  change Epi (F.map l)
  by_cases hx : x ∈ Set.range b.base
  · have hu : (I.algClosurePoint x).base (IsLocalRing.closedPoint _) ∉
        Set.range (complement b).ι.base := by
      rw [Scheme.Opens.range_ι]
      let p : Spec (.of (AlgebraicClosure (I.residueField x))) := IsLocalRing.closedPoint _
      have hmem : I.algClosurePoint x p ∈ Set.range b.base :=
        (I.algClosurePoint_base x p).symm ▸ hx
      exact fun h => h hmem
    obtain ⟨u,hu⟩ := liftBad b x hu
    have : Mono (F.map (ε b)) := monoUnitAt b x ⟨u,hu⟩
    have hi : F.map i = 0 := by
      rw [← cancel_mono (F.map (ε b)),← F.map_comp,kernel.condition,F.map_zero,zero_comp]
    have hz : IsZero (F.obj (kernel (ε b))) :=
      (IsZero.iff_id_eq_zero _).mpr (by
        apply (cancel_mono (F.map i)).mp
        rw [hi,comp_zero,comp_zero])
    exact ⟨fun _ _ _ => hz.eq_of_src _ _⟩
  · have hh : Epi (F.map tr) := epiAt f g hg hne tr ht x (hfree x hx)
    have e : F.map l ≫ F.map i = F.map tr := by rw [← F.map_comp,kernel.lift_ι]
    have : Epi (F.map i) := epi_of_epi_fac e
    have : IsIso (F.map i) := isIso_of_mono_of_epi _
    exact (epi_comp_iff_of_isIso (F.map l) (F.map i)).mp (by rw [e];exact hh)
include hg hs hne htrans hsingle hfree in
set_option maxHeartbeats 1400000 in
theorem branchedSES : ∃ m : (f)_*[A].obj (𝟙_ _) ⟶ ((complement b).ι)_!open[A].obj (𝟙_ _),
    ∃ h : ε f ≫ m = 0, (ShortComplex.mk _ _ h).ShortExact := by
  let H := isLimit_kernelFork_S2Invariants (Λ := Λ₂.{0}) f g hg hne htrans
  obtain ⟨tr,ht⟩ := KernelFork.IsLimit.lift' H (d f g hg) (sq f g hg hs)
  change tr ≫ ε f = d f g hg at ht
  have hm : Mono (ε f) := mono_of_isLimit_fork H
  have h : ε f ≫ tr = 0 := by
    rw [← cancel_mono (ε f),Category.assoc,ht,Limits.zero_comp]
    exact ε_comp_sub_involution_eq_zero f g hg
  have hz := traceZero f b hsingle tr h
  let t := kernel.lift (ε b) tr hz
  have : Epi t := traceEpi f g hg hne b hfree tr ht hz
  let m := t ≫ (kernelOpen b).hom
  let i := (kernelOpen b).inv ≫ kernel.ι (ε b)
  have et : m ≫ i = tr := by simp [m,i,t]
  have hw : ε f ≫ m = 0 := by rw [← cancel_mono i,Category.assoc,et,h,zero_comp]
  refine ⟨m,hw,ShortComplex.ShortExact.mk' ?_ hm (by unfold m;infer_instance)⟩
  apply ShortComplex.exact_of_f_is_kernel
  refine KernelFork.IsLimit.ofι' (ε f) hw ?_
  intro V v hv
  exact KernelFork.IsLimit.lift' H v (by
    change v ≫ d f g hg = 0
    rw [← ht,← et,← Category.assoc,← Category.assoc,hv,zero_comp,zero_comp])

end
end AstraBranch
end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open GouGWXOnePointD1FactorAndDescent GouGWXOnePointSheafComplex AstraGWX AstraK2
open scoped AlgebraicGeometry.Etale MonoidalCategory
namespace AstraBranch
noncomputable section

variable {k R : Type} [Field k] [CommRing R] (ρ : k →+* R) (d : R)
    {Y : Scheme} (b : Y ⟶ sp R) [IsFinite b]
    (hb : ∀ x : PrimeSpectrum R, x ∈ Set.range b.base ↔ d ∈ x.asIdeal)

include hb ρ in
set_option maxHeartbeats 1200000 in
theorem quadSES (hn : (2:k) ≠ 0) :
    ∃ m : (sm (ι d))_*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _) ⟶ ((complement b).ι)_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _),
    ∃ h : Functor.LaxMonoidal.ε (sm (ι d))_*[(ModuleCat.{1} (AstraPower.R 0))] ≫ m = 0, (ShortComplex.mk _ _ h).ShortExact := by
  have : IsIso (sm (AstraK2.τ d)) := ⟨sm (AstraK2.τ d),order d,order d⟩
  refine branchedSES (sm (ι d)) (sm (AstraK2.τ d)) (AstraK2.flip d) (order d)
    (fun _ => gf_ne d _) (fun _ => gf_trans d _) b ?_ ?_
  · intro x hx
    exact repeated d _ ((vanishing d x).mpr ((hb x).mp hx))
  · intro x hx
    let f := ev ((sp R).algClosurePoint x)
    have h : (2:geomK x) ≠ 0 := by simpa only [map_ofNat] using (gouGuard_AstraFiberGeo_map_ne_zero (f.comp ρ)).mpr hn
    exact gf_free d _ h (fun e => hx ((hb x).mpr ((vanishing d x).mp e)))

end
end AstraBranch
end


end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLineClass
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Etale
open scoped AlgebraicGeometry.Etale MonoidalCategory CategoryTheory.Functor
open GouGWXOnePointSheafComplex AstraGWX
namespace AstraOrient
noncomputable section

variable {Λ : Type 1} [CommRing Λ] [Finite Λ] {X Y : Scheme.{0}}

set_option maxHeartbeats 980000 in
lemma finMono {F G : Sheaf Y.smallEtaleTopology (ModuleCat.{1} Λ)} (i : F ≅ G) (e : F ≅ 𝟙_ _) (f : F ⟶ G) :
    Mono f ↔ Epi f := by
  have hs (x : Y) : Mono ((Y.uliftPointSmallEtale x).sheafFiber.map f) ↔
      Epi ((Y.uliftPointSmallEtale x).sheafFiber.map f) := by
    let Φ := pointSmallEtale (Y.algClosurePoint x)
    let P := (Y.uliftPointSmallEtale x).sheafFiber (A := (ModuleCat.{1} Λ))
    have : PreservesFilteredColimitsOfSize.{0,0} (CategoryTheory.forget (ModuleCat.{1} Λ)) :=
      preservesFilteredColimitsOfSize_shrink.{0,1,0,1} _
    let t := P.mapIso (e ≪≫ unitConst Λ Y) ≪≫ (Φ.uliftSheafFiberIso.{1} (ModuleCat.{1} Λ)).app _ ≪≫
      Φ.sheafFiberConstantSheafIso (ModuleCat.of Λ Λ)
    have : Finite (ToType (P.obj F)) := Finite.of_equiv Λ t.symm.toLinearEquiv.toEquiv
    let u := (P.mapIso i).inv
    rw [← mono_comp_iff_of_mono (P.map f) u,← epi_comp_iff_of_isIso (P.map f) u,
      ModuleCat.mono_iff_injective,ModuleCat.epi_iff_surjective]
    exact Finite.injective_iff_surjective
  constructor
  · intro h
    exact epi_of_epi_uliftSheafFiber f fun x => (hs x).mp inferInstance
  · intro h
    exact mono_of_mono_uliftSheafFiber f fun x => (hs x).mpr inferInstance
universe gouIAstraLineClass0u gouIAstraLineClass0v
noncomputable local instance (coeff : Type gouIAstraLineClass0v) [Category.{gouIAstraLineClass0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraLineClass0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraLineClass0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg
noncomputable local instance (coeff : Type gouIAstraLineClass0v) [Category.{gouIAstraLineClass0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraLineClass0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraLineClass0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance (coeff : Type gouIAstraLineClass0v) [Category.{gouIAstraLineClass0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraLineClass0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraLineClass0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).IsTriangulated :=
  astraRStarTriangulated coeff fg
noncomputable local instance (coeff : Type gouIAstraLineClass0v) [Category.{gouIAstraLineClass0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraLineClass0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraLineClass0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).IsTriangulated :=
  astraRShriekTriangulated coeff fg
variable (p : X ⟶ Y) [HasCompactification p]
    {P J V E : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)} {a : J ⟶ V} {b : V ⟶ P} {ab : a ≫ b = 0}
    {u : J ⟶ E} {v : E ⟶ J} {uv : u ≫ v = 0}
set_option maxHeartbeats 980000 in
theorem support (hl : (ShortComplex.mk a b ab).ShortExact) (hb : (ShortComplex.mk u v uv).ShortExact)
    (hp : ∀ n, n ≠ 0 → IsZero ((astraH (ModuleCat.{1} Λ) p n).obj P))
    (hv : ∀ n, n ≠ 2 → IsZero ((astraH (ModuleCat.{1} Λ) p n).obj V))
    (ht : ∀ n : ℤ, Nonempty ((astraH (ModuleCat.{1} Λ) p n).obj J ≅ (astraH (ModuleCat.{1} Λ) p n).obj E))
    (h₁ : (astraH (ModuleCat.{1} Λ) p 1).obj J ≅ 𝟙_ _)
    (h₂ : (astraH (ModuleCat.{1} Λ) p 2).obj J ≅ 𝟙_ _) :
    ∃ z : (sing Λ X).obj P ⟶ ((sing Λ X).obj V)⟦(2:ℤ)⟧, IsIso (R(p)_![(ModuleCat.{1} Λ)].map z) := by
  obtain ⟨i⟩ := ht 1
  obtain ⟨j⟩ := ht 2
  let t := hl.singleTriangle
  let d := hb.singleTriangle
  let e := (shiftFunctorAdd (DerivedCategory _) (1:ℤ) 1).symm.app t.obj₂
  let z := t.mor₃ ≫ (d.mor₃ ≫ t.mor₁⟦(1:ℤ)⟧')⟦(1:ℤ)⟧'
  have : IsIso (R(p)_![(ModuleCat.{1} Λ)].map z) :=
    normal (R(p)_![(ModuleCat.{1} Λ)]) t.mor₁ t.mor₂ t.mor₃ d.mor₁ d.mor₂ d.mor₃
      hl.singleTriangle_distinguished hb.singleTriangle_distinguished hp hv
      (fun f => (finMono i h₁ f).mp) (fun f => (finMono j.symm (j.symm ≪≫ h₂) f).mpr)
  exact ⟨z ≫ e.hom, by rw [Functor.map_comp]; infer_instance⟩

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPunctClass
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Etale
open scoped AlgebraicGeometry.Etale MonoidalCategory CategoryTheory.Functor
open AstraGWX
namespace AstraOrient
noncomputable section

variable {Λ : Type 1} [CommRing Λ] [Finite Λ] {X Y U : Scheme.{0}}

variable (p : X ⟶ Y) [HasCompactification p] [QuasiCompact p]
    (b : Y ⟶ X) [IsFinite b] [Mono b] (hb : b ≫ p = 𝟙 _)
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [HasCompactification (j ≫ p)]



include hb in
set_option maxHeartbeats 1100000 in
theorem punctClass (e : kernel (Functor.LaxMonoidal.ε (b)_*[(ModuleCat.{1} Λ)]) ≅ (j)_!open[(ModuleCat.{1} Λ)].obj (𝟙_ _))
    (hv : ∀ n, n ≠ 2 → IsZero (((astraH (ModuleCat.{1} Λ) p) n).obj (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)))))
    (hi : ((astraH (ModuleCat.{1} Λ) p) 2).obj (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ))) ≅ (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{1} Λ))))
    {E : Sheaf U.smallEtaleTopology (ModuleCat.{1} Λ)} {u : 𝟙_ _ ⟶ E} {v : E ⟶ 𝟙_ _} {uv : u ≫ v = 0}
    (hu : (ShortComplex.mk u v uv).ShortExact)
    (he : Nonempty (R(j ≫ p)_![(ModuleCat.{1} Λ)].obj ((sing Λ U).obj (𝟙_ _)) ≅ R(j ≫ p)_![(ModuleCat.{1} Λ)].obj ((sing Λ U).obj E))) :
    ∃ z : (sing Λ X).obj ((b)_*[(ModuleCat.{1} Λ)].obj (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{1} Λ)))) ⟶ ((sing Λ X).obj (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ))))⟦(2:ℤ)⟧, IsIso (R(p)_![(ModuleCat.{1} Λ)].map z) := by
  let d := Functor.LaxMonoidal.ε (b)_*[(ModuleCat.{1} Λ)]
  have : Epi d := closedEpi b Λ
  let sc := ShortComplex.mk (kernel.ι d) d (kernel.condition d)
  have ses : sc.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel sc (kernelIsKernel d)) inferInstance inferInstance
  have z : (e.inv ≫ kernel.ι d) ≫ d = 0 := by rw [Category.assoc,kernel.condition,comp_zero]
  have hl : (ShortComplex.mk _ _ z).ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ ses
    exact ShortComplex.isoMk e (Iso.refl _) (Iso.refl _) (by simp [sc]) (by simp [sc])
  let G := (j)_!open[(ModuleCat.{1} Λ)]
  obtain ⟨t⟩ := pointPush Λ p b hb (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{1} Λ)))
  let B := (b)_*[(ModuleCat.{1} Λ)].obj (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{1} Λ)))
  have hp (n : ℤ) (hn : n ≠ 0) : IsZero (((astraH (ModuleCat.{1} Λ) p) n).obj B) := by
    apply IsZero.of_iso _ ((DerivedCategory.homologyFunctor _ n).mapIso t)
    rcases hn.lt_or_gt with l|g
    · exact DerivedCategory.isZero_of_isGE _ 0 n l
    · exact DerivedCategory.isZero_of_isLE _ 0 n g
  obtain ⟨⟨e₁⟩,⟨e₂⟩,_⟩ := winCases (fun n => ((astraH (ModuleCat.{1} Λ) p) n).obj (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)))) (fun n => ((astraH (ModuleCat.{1} Λ) p) n).obj B)
    (fun n => ((astraH (ModuleCat.{1} Λ) p) n).obj (G.obj (𝟙_ _))) (astraFront (ModuleCat.{1} Λ) p hl) hv hp
  obtain ⟨o⟩ := openTotal Λ j p (𝟙_ _)
  obtain ⟨o'⟩ := openTotal Λ j p E
  exact support p hl (hu.map_of_exact G)
    hp hv (fun n => ⟨(DerivedCategory.homologyFunctor _ n).mapIso (o.symm ≪≫ he.some ≪≫ o')⟩)
    (e₁ ≪≫ (DerivedCategory.homologyFunctor _ 0).mapIso t ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{1} Λ)))) (e₂ ≪≫ hi)

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberGeo
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraDeform
noncomputable section

variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {k : Type} [Field k] [IsAlgClosed k] {X Y T : Scheme.{0}}
    {f : X ⟶ Y} [HasCompactification f]
    {b : Spec (.of k) ⟶ Y} {p : T ⟶ Spec (.of k)} [HasCompactification p] [QuasiCompact p]
    {i : T ⟶ X}

set_option maxHeartbeats 1200000 in
theorem fiberGeo (sq : IsPullback i p f b)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) (m : ℤ) :
    Nonempty ((pointSmallEtale b).sheafFiber.obj ((astraH (ModuleCat.{1} Λ) f m).obj F) ≅
      H_c(p)[(ModuleCat.{1} Λ)](m).obj ((sing Λ T).obj ((i)^*[(ModuleCat.{1} Λ)].obj F))) := by
  have : PreservesFilteredColimitsOfSize.{0,0} (CategoryTheory.forget (ModuleCat.{1} Λ)) :=
    preservesFilteredColimitsOfSize_shrink.{0,1,0,1} _
  obtain ⟨e⟩ := fiberObj Λ sq F m
  let J := (Spec (.of k)).smallEtaleTopology
  let V := (astraH (ModuleCat.{1} Λ) p m).obj ((i)^*[(ModuleCat.{1} Λ)].obj F)
  let Φ := pointSmallEtale (𝟙 (Spec (.of k)))
  let z := Φ.sheafFiber (A:=(ModuleCat.{1} Λ))
  let a := constantSheafΓAdj J (ModuleCat.{1} Λ)
  let g := Sheaf.Γ J (ModuleCat.{1} Λ)
  have : IsIso (a.counit.app V) := by dsimp [a]; infer_instance
  exact ⟨(sheafFiberPrecompIso b (𝟙 _) (ModuleCat.{1} Λ)).app _ ≪≫
    ((upperStarCompSheafFiberIso (ModuleCat.{1} Λ) b (𝟙 _)).app _).symm ≪≫ z.mapIso e ≪≫
    z.mapIso (asIso (a.counit.app V)).symm ≪≫ Φ.sheafFiberConstantSheafIso (g.obj V) ≪≫
    (AstraHermite.pointAny k Λ p m _).symm⟩
set_option maxHeartbeats 1200000 in
theorem boundOfCharts {U Y : Scheme.{0}} (j : U ⟶ Y)
    (M : Sheaf Y.smallEtaleTopology (ModuleCat.{1} Λ)) (B : ℕ)
    (hB : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ U),
      Finite (ToType ((pointSmallEtale (s ≫ j)).sheafFiber.obj M)) ∧
      Nat.card (ToType ((pointSmallEtale (s ≫ j)).sheafFiber.obj M)) ≤ B)
    (Ω : Type) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ U) :
    Finite (ToType ((pointSmallEtale s).sheafFiber.obj ((j)^*[(ModuleCat.{1} Λ)].obj M))) ∧
    Nat.card (ToType ((pointSmallEtale s).sheafFiber.obj ((j)^*[(ModuleCat.{1} Λ)].obj M))) ≤ B := by
  let z := Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω)))
  let e := (sheafFiberPrecompIso s z (ModuleCat.{1} Λ)).app ((j)^*[(ModuleCat.{1} Λ)].obj M) ≪≫
    (upperStarCompSheafFiberIso (ModuleCat.{1} Λ) j (z ≫ s)).app M
  obtain ⟨hf,hn⟩ := hB _ (z ≫ s)
  exact ⟨Finite.of_equiv _ e.symm.toLinearEquiv.toEquiv,
    (Nat.card_congr e.toLinearEquiv.toEquiv).le.trans hn⟩

end
end AstraDeform

end
end
