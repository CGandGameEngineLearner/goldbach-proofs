import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmH
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIsogeny
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraClosedSES
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCubicBound
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxisAmp
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperJac

private noncomputable abbrev gouGuard_AstraElimPoly_map_ne_zero := @map_ne_zero

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBaseCard
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT
namespace AstraMod.Family
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k))
    [HasCompactification f] (q : ℤ)
set_option maxHeartbeats 1700000 in
abbrev HcTwo (E : Sheaf X.smallEtaleTopology (A 0)) : Type 1 :=
    H_c(f)[A 0](q).obj ((sing (R 0) _).obj E)
set_option maxHeartbeats 1700000 in
theorem boundSES (S : ShortComplex (Sheaf X.smallEtaleTopology (A 0))) (hs : S.ShortExact)
    (h : Finite (HcTwo k f q S.X₁)) (h' : Finite (HcTwo k f q S.X₃)) :
    Nat.card (HcTwo k f q S.X₂) ≤ Nat.card (HcTwo k f q S.X₁) * Nat.card (HcTwo k f q S.X₃) := by
  let J := (Spec (.of k)).smallEtaleTopology
  let G := Sheaf.Γ J (A 0)
  let D := (constantSheaf J (A 0)).asEquivalence
  have : PreservesFiniteColimits G := preservesFiniteColimits_of_natIso
    (D.toAdjunction.rightAdjointUniq (constantSheafΓAdj J (A 0)))
  let u (E : Sheaf X.smallEtaleTopology (A 0)) :
      HcTwo k f q E ≃ G.obj ((astraH (A 0) f q).obj E) :=
    (pointAny k (R 0) f q E).toLinearEquiv.toEquiv
  have : Finite (G.obj ((astraH (A 0) f q).obj S.X₁)) := Finite.of_equiv _ (u S.X₁)
  have : Finite (G.obj ((astraH (A 0) f q).obj S.X₃)) := Finite.of_equiv _ (u S.X₃)
  obtain ⟨a,b,c,d,ab,bc,cd,l,m,r⟩ := astraCenter (A 0) f hs q
  have := finiteMid0 (G.map b) (G.map c)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (m.map G))
  rw [Nat.card_congr (u S.X₂),Nat.card_congr (u S.X₁),Nat.card_congr (u S.X₃)]
  exact exactBound (G.map b).hom.toAddMonoidHom (G.map c).hom.toAddMonoidHom
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (m.map G))

set_option maxHeartbeats 1700000 in
theorem rationalBound (E : Family X) (h : Small k f q E) :
    2 ^ rationalDim (realize k f q E h) ≤ Nat.card (actual k f q E.F 0) := by
  let S := realize k f q E h
  unfold rationalDim
  rw [AstraUCT.rational]
  exact (rank_bound S.seq).trans_eq (Nat.card_congr (S.equiv 0).some)


end
end AstraMod.Family

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLocBound
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k]




set_option maxHeartbeats 950000 in
abbrev geoTwo {X : Scheme} (f : X ⟶ Spec (.of k)) [HasCompactification f] (q : ℤ)
    (E : Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))) : Type 1 :=
    ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).obj (((astraH (ModuleCat.{1} (AstraPower.R 0))) f q).obj E)

set_option maxHeartbeats 950000 in
theorem closedSESbound {X : Scheme} (f : X ⟶ Spec (.of k)) [HasCompactification f] (q : ℤ)
    (S : ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) (hs : S.ShortExact)
    (h : Finite (geoTwo k f q S.X₂)) (h' : Finite (geoTwo k f (q+1) S.X₁)) :
    Nat.card (geoTwo k f q S.X₃) ≤ Nat.card (geoTwo k f q S.X₂) * Nat.card (geoTwo k f (q+1) S.X₁) := by
  let J := (Spec (.of k)).smallEtaleTopology
  let D := (constantSheaf J (ModuleCat.{1} (AstraPower.R 0))).asEquivalence
  have : PreservesFiniteColimits ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) := preservesFiniteColimits_of_natIso
    (D.toAdjunction.rightAdjointUniq (constantSheafΓAdj J (ModuleCat.{1} (AstraPower.R 0))))
  have w := astraFront (ModuleCat.{1} (AstraPower.R 0)) f hs (q+1)
  rw [add_sub_cancel_right] at w
  obtain ⟨a,b,c,d,ab,bc,cd,l,m,r⟩ := w
  have := finiteMid0 (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).map a) (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).map b)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (l.map ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))))
  exact exactBound (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).map a).hom.toAddMonoidHom (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).map b).hom.toAddMonoidHom
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (l.map ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))))

variable (n : ℕ)



set_option maxHeartbeats 950000 in
theorem ambient (hn : (2:k) ≠ 0) (q : ℤ) :
    Finite (geoTwo k (aC k (Fin n)) q (𝟙_ (Sheaf ((aff k (Fin n))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))) ∧ Nat.card (geoTwo k (aC k (Fin n)) q (𝟙_ (Sheaf ((aff k (Fin n))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))) ≤ (if q = 2*(n:ℤ) then 2 else 1) := by
  split
  next h =>
    subst q
    obtain ⟨u⟩ := topRegular k n 0 hn (ModuleCat.of (AstraPower.R 0) (AstraPower.R 0))
    let e : geoTwo k (aC k (Fin n)) (2*(n:ℤ)) (𝟙_ (Sheaf ((aff k (Fin n))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) ≃ (AstraPower.R 0) :=
      (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).mapIso (((astraH (ModuleCat.{1} (AstraPower.R 0))) (aC k (Fin n)) (2*(n:ℤ))).mapIso (unitConst (AstraPower.R 0) (aff k (Fin n))))).toLinearEquiv.toEquiv.trans u
    refine ⟨Finite.of_injective _ e.injective,?_⟩
    rw [Nat.card_congr e,Nat.card_congr Equiv.ulift,Nat.card_eq_fintype_card,ZMod.card]
    exact le_rfl
  next h =>
    have hz : IsZero (((astraH (ModuleCat.{1} (AstraPower.R 0))) (aC k (Fin n)) q).obj (𝟙_ (Sheaf ((aff k (Fin n))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))) := by
      rcases Ne.lt_or_gt h with l|g
      · exact IsZero.of_iso ((topAll k n 0 hn _).1 q l) (((astraH (ModuleCat.{1} (AstraPower.R 0))) (aC k (Fin n)) q).mapIso (unitConst (AstraPower.R 0) (aff k (Fin n))))
      · let K := (sing (AstraPower.R 0) (aff k (Fin n))).obj (𝟙_ (Sheaf ((aff k (Fin n))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))
        have := leV k n (AstraPower.R 0) K 0 (by infer_instance)
        exact DerivedCategory.isZero_of_isLE (R((aC k (Fin n)))_![(ModuleCat.{1} (AstraPower.R 0))].obj K) (0+2*(n:ℤ)) q (by omega)
    have z := ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).map_isZero hz
    let : Subsingleton (geoTwo k (aC k (Fin n)) q (𝟙_ (Sheaf ((aff k (Fin n))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))) := by
      constructor
      intro x y
      have e₀ := IsZero.iff_id_eq_zero _ |>.mp z
      exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e₀) x).trans
        (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e₀) y).symm
    exact ⟨inferInstance,Nat.card_unique.le⟩


end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOpenCard
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (n : ℕ)






set_option maxHeartbeats 1200000 in
abbrev openCard (P : ((aff k (Fin n))).Opens) (q : ℤ) :=
  Nat.card (geoTwo k (aC k (Fin n)) q ((P.ι)_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)))

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAmbientSES
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (n : ℕ)






set_option maxHeartbeats 1200000 in
theorem finiteOpen (hn : (2:k) ≠ 0) (q : ℤ) (P : ((aff k (Fin n))).Opens) :
    Finite (geoTwo k (aC k (Fin n)) q ((P.ι)_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _))) := by
  have := powerExponent k hn 0
  have : LocallyOfFiniteType (aC k (Fin n)) := ftC k _
  have : IsLocallyNoetherian (aff k (Fin n)) := LocallyOfFiniteType.isLocallyNoetherian (aC k (Fin n))
  have := Scheme.IsConstructibleSheaf.openImmersionLowerShriek_of_quasiCompact
    P.ι (𝟙_ (Sheaf (P : Scheme).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))
  have := finiteByProper k (AstraPower.R 0) (aC k (Fin n)) (hasConstructibleDirectImages_of_isProper (𝟙 (Spec (.of k))) _)
    ((P.ι)_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)) q
  exact Finite.of_equiv _ (pointAny k (AstraPower.R 0) (aC k (Fin n)) q ((P.ι)_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _))).toLinearEquiv.toEquiv


set_option maxHeartbeats 1200000 in
theorem localization (hn : (2:k) ≠ 0) {U : Scheme} (b : U ⟶ (aff k (Fin n))) [IsFinite b] [Mono b]
    (q : ℤ) : Nat.card (geoTwo k (aC k (Fin n)) q ((b)_*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _))) ≤
      (if q = 2*(n:ℤ) then 2 else 1) * openCard k n (complement b) (q+1) := by
  let d := Functor.LaxMonoidal.ε (b)_*[(ModuleCat.{1} (AstraPower.R 0))]
  have : Epi d := closedEpi b (AstraPower.R 0)
  let sc := ShortComplex.mk (kernel.ι d) d (kernel.condition d)
  have ses : sc.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel sc (kernelIsKernel d)) inferInstance inferInstance
  let e := (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).mapIso ((astraH (ModuleCat.{1} (AstraPower.R 0)) (aC k (Fin n)) (q+1)).mapIso (kernelOpenAny b (AstraPower.R 0)))).toLinearEquiv.toEquiv
  have := finiteOpen k n hn (q+1) (complement b)
  have h := ambient k n hn q
  exact (closedSESbound k (aC k (Fin n)) q sc ses h.1 (Finite.of_equiv _ e.symm)).trans
    (Nat.mul_le_mul h.2 (Nat.card_congr e).le)

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBundle
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k]




universe gouIAstraBundle0u gouIAstraBundle0v
noncomputable local instance (coeff : Type gouIAstraBundle0v) [Category.{gouIAstraBundle0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraBundle0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraBundle0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg
noncomputable local instance (coeff : Type gouIAstraBundle0v) [Category.{gouIAstraBundle0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraBundle0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraBundle0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance (coeff : Type gouIAstraBundle0v) [Category.{gouIAstraBundle0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraBundle0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraBundle0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).IsTriangulated :=
  astraRStarTriangulated coeff fg
noncomputable local instance (coeff : Type gouIAstraBundle0v) [Category.{gouIAstraBundle0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraBundle0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraBundle0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).IsTriangulated :=
  astraRShriekTriangulated coeff fg
variable {X Y : Scheme} (f : X ⟶ Y) [HasCompactification f] (s : ℕ)
  (g : Y ⟶ Spec (.of k)) [HasCompactification g] [HasCompactification (f ≫ g)]



include g in
set_option maxHeartbeats 1150000 in
theorem bundleLower (hn : (2:k) ≠ 0) (hf : affineFibers f s) :
    (R(f)_![(ModuleCat.{1} (AstraPower.R 0))].obj ((sing (AstraPower.R 0) X).obj (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))))).IsGE ((2*(s:ℤ))) := by
  rw [DerivedCategory.isGE_iff]
  intro q hq
  refine isZero_of_forall_isZero_upperStar_algClosurePoint (AstraPower.R 0) _ fun t => ?_
  obtain ⟨p,sq⟩ := hf t
  obtain ⟨i⟩ := fiberObj (AstraPower.R 0) sq (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) q
  have hn' : (2:geomK t) ≠ 0 := by
    simpa only [map_ofNat] using (gouGuard_AstraElimPoly_map_ne_zero (ev (Y.algClosurePoint t ≫ g))).mpr hn
  exact IsZero.of_iso ((topAll (geomK t) s 0 hn' _).1 q hq)
    (i ≪≫ (astraH (ModuleCat.{1} (AstraPower.R 0)) (aC (geomK t) (Fin s)) q).mapIso
      ((Functor.Monoidal.εIso (p)^*[(ModuleCat.{1} (AstraPower.R 0))]).symm ≪≫ unitConst (AstraPower.R 0) _))

set_option maxHeartbeats 1150000 in
theorem bundleCard (hn : (2:k) ≠ 0) (hf : affineFibers f s)
    (e : (astraH (ModuleCat.{1} (AstraPower.R 0)) f ((2*(s:ℤ)))).obj (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) ≅ (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))) (q : ℤ) :
    Nat.card (geoTwo k (f ≫ g) (q+((2*(s:ℤ)))) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))) = Nat.card (geoTwo k g q (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))) := by
  let K := R(f)_![(ModuleCat.{1} (AstraPower.R 0))].obj ((sing (AstraPower.R 0) X).obj (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))))
  have : K.IsGE ((2*(s:ℤ))) := bundleLower k f s g hn hf
  have : K.IsLE ((2*(s:ℤ))) := (relativeAmp (AstraPower.R 0) f s hf (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))).2
  obtain ⟨M,⟨i⟩⟩ := K.exists_iso_singleFunctor_obj_of_isGE_of_isLE ((2*(s:ℤ)))
  let j := ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ ((2*(s:ℤ)))).app M).symm ≪≫
    ((DerivedCategory.homologyFunctor) _ ((2*(s:ℤ)))).mapIso i.symm ≪≫ e
  obtain ⟨c⟩ := nonempty_iso_rightDerivedLowerShriek_comp (AstraPower.R 0) f g
  let u := ((DerivedCategory.homologyFunctor) _ (q+((2*(s:ℤ))))).mapIso (c.app ((sing (AstraPower.R 0) _).obj (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))) ≪≫
    R(g)_![(ModuleCat.{1} (AstraPower.R 0))].mapIso (i ≪≫ (DerivedCategory.singleFunctor _ ((2*(s:ℤ)))).mapIso j)) ≪≫
    AstraEdge.singleShift R(g)_![(ModuleCat.{1} (AstraPower.R 0))] (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) ((2*(s:ℤ))) (q+((2*(s:ℤ))))
  rw [add_sub_cancel_right] at u
  exact Nat.card_congr (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).mapIso u).toLinearEquiv.toEquiv


end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPiece
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] {X Y : Scheme} (f : X ⟶ Y) (s : ℕ)
    (g : Y ⟶ Spec (.of k)) (U : Y.Opens)

set_option maxHeartbeats 1000000 in
def affinePiece : Prop := ∃ (V : Scheme) (a : V ⟶ X) (p : V ⟶ (U : Scheme))
    (b : V ⟶ aff k (Fin s)), IsPullback a p f U.ι ∧ IsPullback b p (aC k (Fin s)) (U.ι ≫ g)

set_option maxHeartbeats 1000000 in
theorem chartFiber (h : affinePiece k f s g U) (y : Y) (hy : y ∈ U) :
    ∃ u : aff (geomK y) (Fin s) ⟶ X, IsPullback u (aC (geomK y) (Fin s)) f (Y.algClosurePoint y) := by
  obtain ⟨V,a,p,b,ha,hb⟩ := h
  let z := Y.algClosurePoint y
  have H : (IsLocalRing.closedPoint _ : sp (geomK y)) ∈ Set.range (pullback.snd U.ι z) := by
    rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
    have hz : z (IsLocalRing.closedPoint _) = y := Scheme.algClosurePoint_base _ _ _
    exact (congrArg (fun t : Y => t ∈ U) hz).mpr hy
  obtain ⟨w, -⟩ := H
  have : Nonempty (pullback U.ι z : Scheme) := ⟨w⟩
  obtain ⟨u,hu⟩ := (pullback.snd U.ι z).exists_comp_eq_id_of_isAlgClosed
  let t := u ≫ pullback.fst U.ι z
  have ht : t ≫ U.ι = z := by
    unfold t
    rw [Category.assoc, pullback.condition, ←Category.assoc,hu,Category.id_comp]
  let e := ev (t ≫ U.ι ≫ g)
  have sq : IsPullback (sm (MvPolynomial.map (σ:=Fin s) e)) (aC (geomK y) (Fin s))
      (aC k (Fin s)) (t ≫ U.ι ≫ g) := by
    have he : sm e = t ≫ U.ι ≫ g := sm_ev _
    rw [←he]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _ (basePush e s)).flip
  have m := (sq.of_right' hb).paste_horiz ha
  rw [ht] at m
  exact ⟨_,m⟩

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPointTop
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k]



set_option maxHeartbeats 1120000 in
theorem twoIso (M : (ModuleCat.{1} (AstraPower.R 0))) (e : M ≃ (AstraPower.R 0)) : Nonempty (M ≅ ModuleCat.of (AstraPower.R 0) (AstraPower.R 0)) := by
  have : Nontrivial (AstraPower.R 0) := ⟨⟨0,1, by intro h; exact (zero_ne_one : (0 : ZMod 2) ≠ 1) (congrArg ULift.down h)⟩⟩
  let : Nontrivial M := e.symm.injective.nontrivial
  obtain ⟨m,hm⟩ := exists_ne (0:M)
  let f := LinearMap.toSpanSingleton (AstraPower.R 0) M m
  have hf : Function.Injective f := by
    intro x y h
    change x • m = y • m at h
    rcases AstraIncComplex.Λ₂_eq_zero_or_one x with rfl|rfl <;>
      rcases AstraIncComplex.Λ₂_eq_zero_or_one y with rfl|rfl <;> simp_all only [zero_smul, one_smul, hm, Ne.symm hm]
  have hbij : Function.Bijective f := ⟨hf, (Finite.injective_iff_surjective_of_equiv e.symm).mp hf⟩
  exact ⟨(LinearEquiv.ofBijective f hbij).symm.toModuleIso⟩
set_option maxHeartbeats 1120000 in
theorem pointTop (hn : (2:k) ≠ 0) (s : ℕ) :
    Nonempty ((astraH (ModuleCat.{1} (AstraPower.R 0)) (aC k (Fin s)) (2*(s:ℤ))).obj (𝟙_ _) ≅ 𝟙_ _) := by
  let J := (Spec (.of k)).smallEtaleTopology
  let T := constantSheaf J (ModuleCat.{1} (AstraPower.R 0))
  let M := ModuleCat.of (AstraPower.R 0) (AstraPower.R 0)
  let F := astraH (ModuleCat.{1} (AstraPower.R 0)) (aC k (Fin s)) (2*(s:ℤ))
  obtain ⟨u⟩ := topRegular k s 0 hn M
  obtain ⟨v⟩ := twoIso _ u
  let e := T.asEquivalence.toAdjunction.rightAdjointUniq (constantSheafΓAdj J (ModuleCat.{1} (AstraPower.R 0)))
  exact ⟨F.mapIso (unitConst (AstraPower.R 0) _) ≪≫ T.asEquivalence.counitIso.symm.app _ ≪≫
    T.mapIso (e.app _ ≪≫ v) ≪≫ (unitConst (AstraPower.R 0) _).symm⟩

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPieceTop
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] {X Y : Scheme} (f : X ⟶ Y) [HasCompactification f] (s : ℕ)
    (g : Y ⟶ Spec (.of k)) (U : Y.Opens)



set_option maxHeartbeats 1400000 in
theorem pieceTop (hn : (2:k) ≠ 0) (h : affinePiece k f s g U) :
    Nonempty (𝟙_ _ ≅ (U.ι)^*[(ModuleCat.{1} (AstraPower.R 0))].obj ((astraH (ModuleCat.{1} (AstraPower.R 0)) f ((2*(s:ℤ)))).obj (𝟙_ _))) := by
  obtain ⟨V,a,p,b,ha,hb⟩ := h
  have : HasCompactification p := HasCompactification.of_isPullback hb
  have : QuasiCompact p := MorphismProperty.of_isPullback hb inferInstance
  obtain ⟨i⟩ := fiberObj (AstraPower.R 0) ha (𝟙_ _) ((2*(s:ℤ)))
  obtain ⟨j⟩ := fiberObj (AstraPower.R 0) hb (𝟙_ _) ((2*(s:ℤ)))
  obtain ⟨d⟩ := pointTop k hn s
  let e := (Functor.Monoidal.εIso (b)^*[(ModuleCat.{1} (AstraPower.R 0))]).symm ≪≫ Functor.Monoidal.εIso (a)^*[(ModuleCat.{1} (AstraPower.R 0))]
  exact ⟨Functor.Monoidal.εIso (U.ι ≫ g)^*[(ModuleCat.{1} (AstraPower.R 0))] ≪≫ (U.ι ≫ g)^*[(ModuleCat.{1} (AstraPower.R 0))].mapIso d.symm ≪≫
    j ≪≫ (astraH (ModuleCat.{1} (AstraPower.R 0)) p ((2*(s:ℤ)))).mapIso e ≪≫ i.symm⟩

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCoverBridge
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

section
variable (k : Type) [Field k] [IsAlgClosed k] (L r : ℕ) (P : (aff k (Fin L ⊕ Fin r)).Opens) (q : ℤ)
set_option maxHeartbeats 510000 in
abbrev bareCard := Nat.card (actual k (aC k (Fin L)) q (slice k L r P (unit (P : Scheme))).F 0)
set_option maxHeartbeats 510000 in
theorem boundSESfamily {X : Scheme} (f : X ⟶ Spec (.of k)) [HasCompactification f]
    (M N : Family X) (S : ShortComplex (Sheaf X.smallEtaleTopology (A 0))) (hs : S.ShortExact)
    (e1 : S.X₁ = M.F 0) (e2 : S.X₂ = N.F 0) (e3 : S.X₃ = M.F 0)
    (h : Small k f q M) :
    Nat.card (actual k f q N.F 0) ≤ Nat.card (actual k f q M.F 0) * Nat.card (actual k f q M.F 0) := by
  have h₀ : Finite (HcTwo k f q (M.F 0)) := h.1
  have t := boundSES k f q S hs (e1.symm ▸ h₀) (e3.symm ▸ h₀)
  rw [e1,e2,e3] at t
  exact t
set_option maxHeartbeats 510000 in
theorem boundModTwo {U : Scheme} (f : U ⟶ (P : Scheme)) [IsFinite f]
    (g : U ⟶ U) [IsFinite g] (hg : g ≫ f = f) (hsq : g ≫ g = 𝟙 _)
    (hne : ∀ x : (P : Scheme), Nonempty (Scheme.Hom.GeometricFiber f ((P : Scheme).algClosurePoint x)))
    (htrans : ∀ (x : (P : Scheme)) (u v : Scheme.Hom.GeometricFiber f ((P : Scheme).algClosurePoint x)),
      v = u ∨ v.1 = u.1 ≫ g)
    (hfree : ∀ (x : (P : Scheme)) (u : Scheme.Hom.GeometricFiber f ((P : Scheme).algClosurePoint x)),
      u.1 ≠ u.1 ≫ g)
    (h : SmallU k L r P (unit (P : Scheme)) q) :
    Nat.card (actual k (aC k (Fin L)) q (slice k L r P (cover f)).F 0) ≤
      bareCard k L r P q * bareCard k L r P q := by
  obtain ⟨tr,z,hx⟩ := AstraTrace.doubleSES f g hg hsq hne htrans hfree
  let Z := (zeroMap k L r ∣_ P)^*[A 0]
  let J := ((zeroMap k L r ⁻¹ᵁ P).ι)_!open[A 0]
  have ht := (hx.map_of_exact Z).map_of_exact J
  exact boundSESfamily k q (aC k (Fin L)) (slice k L r P (unit (P : Scheme)))
    (slice k L r P (cover f)) _ ht rfl rfl rfl h

set_option maxHeartbeats 510000 in
lemma transSq (a b c : ℕ) (h : 2^a ≤ b) (h' : b ≤ c*c) : 2^a ≤ c^2 :=
  Nat.le_trans h (h'.trans_eq (pow_two c).symm)
set_option maxHeartbeats 510000 in
theorem coverBound {U : Scheme} (f : U ⟶ (P : Scheme)) [IsFinite f]
    (g : U ⟶ U) [IsFinite g] (hg : g ≫ f = f) (hsq : g ≫ g = 𝟙 _)
    (hne : ∀ x : (P : Scheme), Nonempty (Scheme.Hom.GeometricFiber f ((P : Scheme).algClosurePoint x)))
    (htrans : ∀ (x : (P : Scheme)) (u v : Scheme.Hom.GeometricFiber f ((P : Scheme).algClosurePoint x)),
      v = u ∨ v.1 = u.1 ≫ g)
    (hfree : ∀ (x : (P : Scheme)) (u : Scheme.Hom.GeometricFiber f ((P : Scheme).algClosurePoint x)),
      u.1 ≠ u.1 ≫ g)
    (h : SmallU k L r P (unit (P : Scheme)) q) (c : SmallU k L r P (cover f) q) :
    2 ^ bU k L r P (cover f) q c ≤ (bareCard k L r P q)^2 := by
  exact transSq (bU k L r P (cover f) q c)
    (Nat.card (actual k (aC k (Fin L)) q (slice k L r P (cover f)).F 0))
    (bareCard k L r P q)
    (rationalBound k (aC k (Fin L)) q (slice k L r P (cover f)) c)
    (boundModTwo k L r P q f g hg hsq hne htrans hfree h)

end

variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)





set_option maxHeartbeats 510000 in
theorem gwxBettiOfSmall (hn : (2:k) ≠ 0) (q : ℤ) (h : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q) :
    ∃ c : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q,
      2 ^ bU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q c ≤ (bareCard k L r (W (L,r) a b D hs hb hdeg hD) q)^2 := by
  have hf := gwxFree L r a b D hs hb hdeg hD hn
  have c := smallCover k L r (W (L,r) a b D hs hb hdeg hD) q (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckSq (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))
    (fun x => inhabited (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) (fun x => transitive (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) hf h
  exact ⟨c,coverBound k L r (W (L,r) a b D hs hb hdeg hD) q (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckSq (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))
    (fun x => inhabited (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) (fun x => transitive (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) hf h c⟩

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraDoubleBound
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section


variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)





set_option maxHeartbeats 510000 in
theorem gwxBetti (hn : (2:k) ≠ 0) (q : ℤ) :
    ∃ c : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q,
      2 ^ bU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q c ≤ (bareCard k L r (W (L,r) a b D hs hb hdeg hD) q)^2 := by
  have h := smallU k L r (W (L,r) a b D hs hb hdeg hD) hn q
  have hf := gwxFree L r a b D hs hb hdeg hD hn
  have c := smallCover k L r (W (L,r) a b D hs hb hdeg hD) q (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckSq (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))
    (fun x => inhabited (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) (fun x => transitive (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) hf h
  exact ⟨c,coverBound k L r (W (L,r) a b D hs hb hdeg hD) q (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckSq (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))
    (fun x => inhabited (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) (fun x => transitive (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) hf h c⟩

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTotal
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)









set_option maxHeartbeats 510000 in
theorem gwxTotal (hn : (2:k) ≠ 0)
    (S : Finset ℤ) (v t : ℤ → ℕ)
    (hu : ∀ i ∈ S, bareCard k L r (W (L,r) a b D hs hb hdeg hD) i ≤ v i * t i)
    (hv : ∏ i ∈ S, v i ≤ 2)
    (ht : ∏ i ∈ S, t i ≤ 2^(6 * 5^(L + 2*(2*r-s+D.natDegree)))) :
    ∃ c : ∀ i : ℤ, SmallU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) i,
      ∑ i ∈ S, bU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) i (c i) ≤ (1 + 6 * 5^(L + 2*(2*r-s+D.natDegree))) * 2 := by
  choose c e using gwxBetti L r a b D hs hb hdeg hD hn
  exact ⟨c,cubic_reduction (fun i _ => e i) hu hv ht⟩


end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraEmbed
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k]




set_option maxHeartbeats 1200000 in
theorem embedCard {U : Scheme} (L n : ℕ)
    (j : U ⟶ aff k (Fin L)) [IsOpenImmersion j] [QuasiCompact j]
    (b : U ⟶ aff k (Fin n)) [IsFinite b] (q : ℤ)
    (e : j ≫ aC k (Fin L) = b ≫ aC k (Fin n)) :
    Nat.card (geoTwo k (aC k (Fin L)) q ((j)_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _))) =
      Nat.card (geoTwo k (aC k (Fin n)) q ((b)_*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _))) := by
  have : HasCompactification (j ≫ aC k (Fin L)) :=
    HasCompactification.comp_of_isOpenImmersion _ _
  have : HasCompactification (b ≫ aC k (Fin n)) := by rw [←e]; infer_instance
  obtain ⟨u⟩ := openTotal (AstraPower.R 0) j (aC k (Fin L)) (𝟙_ _)
  obtain ⟨v⟩ := finTotal (AstraPower.R 0) b (aC k (Fin n)) (𝟙_ _)
  have t : ∀ (f g : U ⟶ Spec (.of k)) [HasCompactification f] [HasCompactification g],
      f = g → Nonempty (R(f)_![(ModuleCat.{1} (AstraPower.R 0))].obj ((sing (AstraPower.R 0) _).obj (𝟙_ _)) ≅
        R(g)_![(ModuleCat.{1} (AstraPower.R 0))].obj ((sing (AstraPower.R 0) _).obj (𝟙_ _))) := by
    intro f g hf hg eq
    subst g
    exact ⟨Iso.refl _⟩
  obtain ⟨w⟩ := t _ _ e
  exact Nat.card_congr (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).mapIso ((DerivedCategory.homologyFunctor _ q).mapIso
    (u.symm ≪≫ w ≪≫ v))).toLinearEquiv.toEquiv

variable (L r : ℕ) (P : (aff k (Fin L ⊕ Fin r)).Opens)

set_option maxHeartbeats 1200000 in
theorem asOpen (q : ℤ) : bareCard k L r P q = openCard k L ((zeroMap k L r ⁻¹ᵁ P)) q := by
  let j := (((zeroMap k L r ⁻¹ᵁ P))).ι
  let z := zeroMap k L r ∣_ P
  let e := ((j)_!open[(ModuleCat.{1} (AstraPower.R 0))]).mapIso (Functor.Monoidal.εIso (z)^*[(ModuleCat.{1} (AstraPower.R 0))]).symm
  let a := pointAny k (AstraPower.R 0) (aC k (Fin L)) q ((slice k L r P (unit (P : Scheme))).F 0)
  let u := ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).mapIso ((astraH (ModuleCat.{1} (AstraPower.R 0)) (aC k (Fin L)) q).mapIso e)
  exact Nat.card_congr (a ≪≫ u).toLinearEquiv.toEquiv

set_option maxHeartbeats 1200000 in
theorem embedBound (n : ℕ) (b : (((zeroMap k L r ⁻¹ᵁ P)) : Scheme) ⟶ aff k (Fin n)) [IsFinite b] [Mono b]
    (e : (((zeroMap k L r ⁻¹ᵁ P))).ι ≫ aC k (Fin L) = b ≫ aC k (Fin n)) (hn : (2:k) ≠ 0) (q : ℤ) :
    bareCard k L r P q ≤ (if q = 2*(n:ℤ) then 2 else 1) * openCard k n (complement b) (q+1) := by
  have : LocallyOfFiniteType (aC k (Fin L)) := ftC k _
  have : IsLocallyNoetherian (aff k (Fin L)) := LocallyOfFiniteType.isLocallyNoetherian (aC k (Fin L))
  exact (asOpen k L r P q).le.trans ((embedCard k L n (((zeroMap k L r ⁻¹ᵁ P))).ι b q e).le.trans
    (localization k n hn b q))
set_option maxHeartbeats 1200000 in
theorem ambientProduct (n : ℕ) (S : Finset ℤ) :
    ∏ q ∈ S, (if q = 2*(n:ℤ) then 2 else 1 : ℕ) ≤ 2 := by
  by_cases h : 2*(n:ℤ) ∈ S
  · rw [Finset.prod_eq_single_of_mem _ h (fun q _ hn => if_neg hn),if_pos rfl]
  · rw [Finset.prod_eq_one (fun q hq => if_neg (show q ≠ 2*(n:ℤ) from fun e => h (e ▸ hq)))]
    decide


end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraWeight
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraUCT AstraPower AstraMod AstraMod.Family
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k]



variable {X : Scheme} (g : X ⟶ Spec (.of k)) [HasCompactification g]
set_option maxHeartbeats 1200000 in
def weight (E : Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))) (d : ℕ) : Prop :=
    (∀ q, Finite (geoTwo k g q E)) ∧ ∀ S : Finset ℤ, ∏ i ∈ S, Nat.card (geoTwo k g i E) ≤ 2^d
set_option maxHeartbeats 1200000 in
theorem ambientWeight (n : ℕ) (hn : (2:k) ≠ 0) : weight k (aC k (Fin n)) (𝟙_ _) 1 := by
  refine ⟨fun q => (ambient k n hn q).1, fun S => ?_⟩
  exact (Finset.prod_le_prod (fun q _ => (ambient k n hn q).2)).trans (ambientProduct n S)
set_option maxHeartbeats 1200000 in
theorem weightIso {E F : Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))} (e : E ≅ F) (d : ℕ) :
    weight k g E d ↔ weight k g F d := by
  let v (q : ℤ) := (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).mapIso ((astraH (ModuleCat.{1} (AstraPower.R 0)) g q).mapIso e)).toLinearEquiv.toEquiv
  exact ⟨fun h => ⟨fun q => by have := h.1 q; exact Finite.of_equiv _ (v q),fun S =>
    (Finset.prod_congr rfl (fun q _ => (Nat.card_congr (v q)).symm)).le.trans (h.2 S)⟩,
    fun h => ⟨fun q => by have := h.1 q; exact Finite.of_equiv _ (v q).symm, fun S =>
      (Finset.prod_congr rfl (fun q _ => Nat.card_congr (v q))).le.trans (h.2 S)⟩⟩
set_option maxHeartbeats 1200000 in
theorem weightPush {Y : Scheme} (f : Y ⟶ X) [IsFinite f] [QuasiCompact g]
    [HasCompactification (f ≫ g)] (d : ℕ) :
    weight k (f ≫ g) (𝟙_ _) d ↔ weight k g ((f)_*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)) d := by
  obtain ⟨e⟩ := finTotal (AstraPower.R 0) f g (𝟙_ _)
  let v (q : ℤ) : geoTwo k (f ≫ g) q (𝟙_ _) ≃ geoTwo k g q ((f)_*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)) := (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).mapIso ((DerivedCategory.homologyFunctor _ q).mapIso e)).toLinearEquiv.toEquiv
  exact ⟨fun h => ⟨fun q => by have := h.1 q; exact Finite.of_equiv _ (v q),fun S =>
    (Finset.prod_congr rfl (fun q _ => (Nat.card_congr (v q)).symm)).le.trans (h.2 S)⟩,
    fun h => ⟨fun q => by have := h.1 q; exact Finite.of_equiv _ (v q).symm, fun S =>
      (Finset.prod_congr rfl (fun q _ => Nat.card_congr (v q))).le.trans (h.2 S)⟩⟩


end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraKatzTransfer
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k]



variable (n : ℕ) (P : (aff k (Fin n)).Opens)

set_option maxHeartbeats 1550000 in
theorem openTotalCard [HasCompactification ((P.ι ≫ aC k (Fin n)))] (q : ℤ) :
    openCard k n P q = Nat.card (geoTwo k ((P.ι ≫ aC k (Fin n))) q (𝟙_ _)) := by
  have : LocallyOfFiniteType (aC k (Fin n)) := ftC k _
  have : IsLocallyNoetherian (aff k (Fin n)) := LocallyOfFiniteType.isLocallyNoetherian (aC k (Fin n))
  obtain ⟨e⟩ := openTotal (AstraPower.R 0) P.ι (aC k (Fin n)) (𝟙_ _)
  exact Nat.card_congr (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).mapIso ((DerivedCategory.homologyFunctor _ q).mapIso e.symm)).toLinearEquiv.toEquiv

set_option maxHeartbeats 1550000 in
theorem complementBudget {X : Scheme} (f : X ⟶ (P : Scheme)) [HasCompactification f]
    [HasCompactification (f ≫ ((P.ι ≫ aC k (Fin n))))] (s : ℕ) {ι : Type} (U : ι → (P : Scheme).Opens)
    (h : ∀ y : (P : Scheme), ∃ i, y ∈ U i) (c : ∀ i, affinePiece k f s ((P.ι ≫ aC k (Fin n))) (U i))
    (hn : (2:k) ≠ 0) {d : ℕ} (ht : weight k (f ≫ ((P.ι ≫ aC k (Fin n)))) (𝟙_ _) d) (S : Finset ℤ) :
    ∏ i ∈ S, openCard k n P (i+1) ≤ 2^d := by
  have : HasCompactification ((P.ι ≫ aC k (Fin n))) := HasCompactification.comp_of_isOpenImmersion _ _
  have hf : affineFibers f s := by
    intro y
    obtain ⟨i,hi⟩ := h y
    exact chartFiber k f s ((P.ι ≫ aC k (Fin n))) (U i) (c i) y hi
  obtain ⟨e⟩ := glued U ((astraH (ModuleCat.{1} (AstraPower.R 0)) f (2*(s:ℤ))).obj (𝟙_ _))
    h (fun i => (pieceTop k f s ((P.ι ≫ aC k (Fin n))) (U i) hn (c i)).some)
  let φ (i : ℤ) := i+1+2*(s:ℤ)
  have w := ht.2 (S.image φ)
  have inj : Function.Injective φ := by intro x y e; unfold φ at e; omega
  rw [Finset.prod_image inj.injOn] at w
  refine le_trans (le_of_eq (Finset.prod_congr rfl ?_)) w
  intro i _
  exact (openTotalCard k n P (i+1)).trans (bundleCard k f s ((P.ι ≫ aC k (Fin n))) hn hf e (i+1)).symm

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraElimPiece
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AstraGWX AstraHermite
namespace AstraElim
noncomputable section

variable (k : Type) [Field k] {A : Type} [CommRing A] (ψ : k →+* A)
    {s : ℕ} (P : Fin (s+1) → A) (U : (sp A).Opens) (h : cut P U) (i : Fin (s+1))
set_option maxHeartbeats 1200000 in
theorem piece : AstraK2.affinePiece k (proj P U h) s (U.ι ≫ sm ψ) (localize P U h i).opensRange := by
  let B := Localization.Away (P i)
  let W := MvPolynomial (Fin s) B
  let z := localize P U h i
  let e := z.isoOpensRange
  let p := sm (MvPolynomial.C : B →+* W)
  have u : IsUnit (loc P i (P i)) := IsLocalization.Away.algebraMap_isUnit (P i)
  let a := sm (rep P i (loc P i) u)
  let b := sm (MvPolynomial.map (σ:=Fin s) ((loc P i).comp ψ))
  have ha : IsPullback a p (sm (ι P)) (sm (loc P i)) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (push P i (loc P i) u)).flip
  have hb : IsPullback b p (aC k (Fin s)) (z ≫ U.ι ≫ sm ψ) := by
    dsimp only [z]
    rw [← Category.assoc,loc_fac]
    unfold sm
    rw [← Spec.map_comp]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _ (basePush ((loc P i).comp ψ) s)).flip
  have m : IsPullback (𝟙 _) (proj P U h) (sm (ι P)) U.ι :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp,proj_fac]⟩
  have ha' : IsPullback a p (proj P U h) z := by
    refine IsPullback.of_right ?_ ?_ m
    · dsimp only [z]
      rw [Category.comp_id, loc_fac]
      exact ha
    · apply (cancel_mono U.ι).mp
      dsimp only [z]
      rw [Category.assoc, proj_fac, Category.assoc,loc_fac]
      exact ha.w
  refine ⟨sp W,a,p ≫ e.hom,b,?_,?_⟩
  · exact ha'.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [e,z])
  · exact hb.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [e,z])

end
end AstraElim

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraElimBound
section
section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Etale AstraGWX AstraHermite
open scoped MonoidalCategory
namespace AstraElim
noncomputable section

variable {A : Type} [CommRing A] {s : ℕ} (P : Fin (s+1) → A)
set_option maxHeartbeats 1500000 in
instance finProj : LocallyOfFiniteType (sm (ι P)) := by
  rw [sm, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.FiniteType.comp_surjective (g := mk P)
    (RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType A (M (A:=A) (s:=s))))
    Ideal.Quotient.mk_surjective
set_option maxHeartbeats 1500000 in
instance compactProj (U : (sp A).Opens) (h : cut P U) :
    HasCompactification (proj P U h) := by
  have : LocallyOfFiniteType (proj P U h ≫ U.ι) := by rw [proj_fac]; exact finProj _
  have := locallyOfFiniteType_of_comp (proj P U h) U.ι
  have : QuasiCompact (proj P U h ≫ U.ι) := by rw [proj_fac]; infer_instance
  have := QuasiCompact.of_comp (proj P U h) U.ι
  exact HasCompactification.of_isQuasiAffine _
variable (k : Type) [Field k] {n : ℕ}
    (Q : Fin (s+1) → MvPolynomial (Fin n) k)
set_option maxHeartbeats 1500000 in
instance compactTotal : HasCompactification (sm (ι Q) ≫ aC k (Fin n)) := by
  have : LocallyOfFiniteType (aC k (Fin n)) := ftC k _
  exact HasCompactification.of_isQuasiAffine _
set_option maxHeartbeats 1500000 in
theorem budget [IsAlgClosed k] (U : (aff k (Fin n)).Opens) (h : cut Q U)
    (hn : (2:k) ≠ 0) {d : ℕ}
    (ht : AstraK2.weight k (sm (ι Q) ≫ aC k (Fin n)) (𝟙_ _) d) (S : Finset ℤ) :
    ∏ i ∈ S, AstraK2.openCard k n U (i+1) ≤ 2^d := by
  have : HasCompactification (proj Q U h ≫ U.ι ≫ aC k (Fin n)) := by
    rw [←Category.assoc,proj_fac]
    exact compactTotal _ _
  refine AstraK2.complementBudget k n U (proj Q U h) s
    (fun i => (localize Q U h i).opensRange) (covers Q U h)
    (piece k MvPolynomial.C Q U h) hn ?_ S
  simp only [←Category.assoc,proj_fac]
  exact ht

end
end AstraElim

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraWeightAlong
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraUCT AstraPower
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k]



variable {Y : Scheme} (g : Y ⟶ Spec (.of k)) [HasCompactification g]
set_option maxHeartbeats 1150000 in
theorem weightAlong [QuasiCompact g] {X : Scheme} {f : X ⟶ Spec (.of k)} [HasCompactification f]
    [QuasiCompact f] (i : X ⟶ Y) [IsIso i] {d : ℕ} (h : weight k g (𝟙_ _) d) (e : i ≫ g = f) :
    weight k f (𝟙_ _) d := by
  obtain ⟨w⟩ := isoTotal (AstraPower.R 0) g f i e
  let v (q : ℤ) : geoTwo k f q (𝟙_ _) ≃ geoTwo k g q (𝟙_ _) :=
    (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).mapIso ((DerivedCategory.homologyFunctor _ q).mapIso w)).toLinearEquiv.toEquiv
  exact ⟨fun q => by have := h.1 q; exact Finite.of_equiv _ (v q).symm, fun S =>
    (Finset.prod_congr rfl (fun q _ => Nat.card_congr (v q))).le.trans (h.2 S)⟩
set_option maxHeartbeats 1150000 in
theorem weightZero [IsEmpty Y] : weight k g (𝟙_ _) 0 := by
  have h : IsZero (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) :=
    isZero_of_forall_isZero_upperStar_algClosurePoint (AstraPower.R 0) _ fun y => isEmptyElim y
  have u (q : ℤ) : Subsingleton (geoTwo k g q (𝟙_ _)) := by
    have : (astraH (ModuleCat.{1} (AstraPower.R 0)) g q).Additive := by unfold astraH; infer_instance
    have z := ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).map_isZero ((astraH (ModuleCat.{1} (AstraPower.R 0)) g q).map_isZero h)
    constructor
    intro x y
    have e₀ := IsZero.iff_id_eq_zero _ |>.mp z
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e₀) x).trans
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e₀) y).symm
  exact ⟨fun q => inferInstance, fun S => by rw [pow_zero, Finset.prod_eq_one (fun q _ => Nat.card_unique)]⟩


end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraElimPoly
section
section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Etale AstraGWX AstraHermite MvPolynomial
open scoped MonoidalCategory
namespace AstraElim
noncomputable section

variable {k : Type} [Field k] {n s : ℕ} (p : R k n) (Q : Fin (s+1) → R k n)
set_option maxHeartbeats 1400000 in
abbrev closed := sm (Ideal.Quotient.mk (V p))
set_option maxHeartbeats 1400000 in
abbrev hyp := closed p ≫ aC k (Fin n)
set_option maxHeartbeats 1400000 in
instance : IsClosedImmersion (closed p) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
set_option maxHeartbeats 1400000 in
instance : HasCompactification (hyp p) := by
  have := ftC k (Fin n)
  exact HasCompactification.of_isQuasiAffine _
set_option maxHeartbeats 1400000 in
abbrev iFlat := sm (flatten Q).symm.toRingHom
set_option maxHeartbeats 1400000 in
lemma sm_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    sm (g.comp f) = sm g ≫ sm f := by unfold sm;rw [CommRingCat.ofHom_comp,Spec.map_comp]
set_option maxHeartbeats 1400000 in
instance : IsIso (iFlat Q) := by
  let e := (flatten Q).symm
  refine ⟨sm e.symm.toRingHom,?_,?_⟩
  · have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun w => e.apply_symm_apply w
    change sm e.toRingHom ≫ _ = _
    rw [← sm_comp,h];exact Spec.map_id _
  · have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
      RingHom.ext fun w => e.symm_apply_apply w
    change _ ≫ sm e.toRingHom = _
    rw [← sm_comp,h];exact Spec.map_id _
set_option maxHeartbeats 1400000 in
theorem iFlat_over : iFlat Q ≫ hyp (cubic Q) = sm (ι Q) ≫ aC k (Fin n) := by
  change sm _ ≫ sm _ ≫ sm C = sm (ι Q) ≫ sm C
  rw [← sm_comp,← sm_comp,← sm_comp]
  apply congrArg sm
  apply RingHom.ext
  intro w
  change (flatten Q).symm (Ideal.Quotient.mk (V (cubic Q)) (C w)) = ι Q (C w)
  rw [←flattenC Q,(flatten Q).symm_apply_apply]
set_option maxHeartbeats 1400000 in
theorem cubicBound [IsAlgClosed k] (U : (aff k (Fin n)).Opens) (h : cut Q U)
    (hn : (2:k) ≠ 0) {d : ℕ} (ht : AstraK2.weight k (hyp (cubic Q)) (𝟙_ _) d) (S : Finset ℤ) :
    ∏ i ∈ S, AstraK2.openCard k n U (i+1) ≤ 2^d :=
  budget k Q U h hn (AstraK2.weightAlong k (hyp (cubic Q)) (iFlat Q) ht (iFlat_over Q)) S

end
end AstraElim

end
end
