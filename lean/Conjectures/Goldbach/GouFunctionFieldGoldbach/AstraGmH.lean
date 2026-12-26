import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberGeo
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiniteLayers
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.BaseChange.RestrictScalars
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIsogeny
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Finiteness.ConstructibleDirectImage
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Point
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.ExtensionByZero
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.Monoidal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.InvertibleExponent
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Finiteness.Proper
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraClosedSES

private noncomputable abbrev gouGuard_AstraGmH_map_ne_zero := @map_ne_zero

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTopBase
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
open AstraGWX GouGWXOnePointSheafComplex AstraPower
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (r N : ℕ)







set_option maxHeartbeats 2500000 in
abbrev topData (M : (ModuleCat.{1} (AstraPower.R N))) :=
    (∀ p : ℤ, p < ((2*(r:ℤ))) → IsZero (((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin r))) p).obj (CF (AstraPower.R N) (aff k (Fin r)) M))) ∧
    Nonempty ((((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).obj (((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin r))) ((2*(r:ℤ)))).obj (CF (AstraPower.R N) (aff k (Fin r)) M))) ≃ (((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).obj (CF (AstraPower.R N) (Spec (.of k)) M)))
set_option maxHeartbeats 2500000 in
theorem topBase (hn : (2:k) ≠ 0) (M : (ModuleCat.{1} (AstraPower.R N))) (hm : ∀ x : M, (2:(AstraPower.R N)) • x = 0) :
    topData k r N M := by
  obtain ⟨B,⟨e⟩⟩ := AstraPower.descent N M hm
  obtain ⟨u⟩ := shiftV k r hn B
  let F := Sheaf.restrictScalars ((Spec (.of k))).smallEtaleTopology (φ N)
  let T := (DerivedCategory.singleFunctor _ ((2*(r:ℤ)))).obj (CF Λ₂.{0} (Spec (.of k)) B)
  let c (X : Scheme) : (Sheaf.restrictScalars X.smallEtaleTopology (φ N)).obj
      (CF Λ₂.{0} X B) ≅ CF (AstraPower.R N) X M := by
    have : X.smallEtaleTopology.PreservesSheafification (ModuleCat.restrictScalars.{1} (φ N)) :=
      Sheaf.preservesSheafification_of_adjunction _ (ModuleCat.restrictCoextendScalarsAdj.{1,1,1} (φ N))
    exact (constantCommuteCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{1} (φ N))).app B ≪≫
      (constantSheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))).mapIso e
  let i (p : ℤ) : ((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin r))) p).obj (CF (AstraPower.R N) (aff k (Fin r)) M) ≅ F.obj ((DerivedCategory.homologyFunctor _ p).obj T) :=
    ((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin r))) p).mapIso (c (aff k (Fin r))).symm ≪≫ (resH (φ N) (aC k (Fin r)) _ p).symm ≪≫
      F.mapIso ((DerivedCategory.homologyFunctor _ p).mapIso u)
  constructor
  · intro p hp
    exact IsZero.of_iso (Functor.map_isZero F (DerivedCategory.isZero_of_isGE T ((2*(r:ℤ))) p hp)) (i p)
  · exact ⟨(((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).mapIso (i ((2*(r:ℤ))) ≪≫ F.mapIso ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ _).app _) ≪≫ c (Spec (.of k)))).toLinearEquiv.toEquiv⟩

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTopAll
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
open AstraGWX GouGWXOnePointSheafComplex AstraPower
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (r N : ℕ)







set_option maxHeartbeats 2500000 in
theorem topAll (hn : (2:k) ≠ 0) (M : (ModuleCat.{1} (AstraPower.R N))) : topData k r N M := by
  apply AstraPower.induct N (topData k r N) (topBase k r N hn) _ M
  intro S h ha hb
  let U := constantSheaf ((aff k (Fin r))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))
  let J := ((Spec (.of k))).smallEtaleTopology
  let T := constantSheaf J (ModuleCat.{1} (AstraPower.R N))
  have : PreservesFiniteLimits U := comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have : PreservesFiniteColimits U := comp_preservesFiniteColimits (Functor.const _) (presheafToSheaf _ _)
  have : PreservesFiniteLimits T := comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have : PreservesFiniteColimits T := comp_preservesFiniteColimits (Functor.const _) (presheafToSheaf _ _)
  have : PreservesFiniteColimits ((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))) := preservesFiniteColimits_of_natIso
    (T.asEquivalence.toAdjunction.rightAdjointUniq (constantSheafΓAdj J (ModuleCat.{1} (AstraPower.R N))))
  have w := astraCenter (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin r)) (h.map_of_exact U)
  constructor
  · intro p hp
    obtain ⟨f,g,l,i,fg,gl,li,a,b,c⟩ := w p
    exact b.isZero_X₂ ((ha.1 p hp).eq_of_src _ _) ((hb.1 p hp).eq_of_tgt _ _)
  · obtain ⟨f,g,l,i,fg,gl,li,a,b,c⟩ := w ((2*(r:ℤ)))
    let K := (sing (AstraPower.R N) (aff k (Fin r))).obj (U.obj S.X₁)
    have := leV k r (AstraPower.R N) K 0 (by infer_instance)
    have z : IsZero (((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin r))) (((2*(r:ℤ)))+1)).obj (U.obj S.X₁)) :=
      DerivedCategory.isZero_of_isLE _ (0+((2*(r:ℤ)))) (((2*(r:ℤ)))+1) (by omega)
    have hs := ShortComplex.ShortExact.mk' b
      (a.mono_g ((hb.1 (((2*(r:ℤ)))-1) (by omega)).eq_of_src _ _)) (c.epi_f (z.eq_of_tgt _ _))
    obtain ⟨e⟩ := ha.2
    obtain ⟨u⟩ := hb.2
    exact ⟨(sesEquiv _ (hs.map_of_exact ((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))))).trans ((Equiv.prodCongr u e).trans
      (sesEquiv _ ((h.map_of_exact T).map_of_exact ((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))))).symm)⟩

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraEdgePower
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
open AstraGWX GouGWXOnePointSheafComplex AstraPower
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (r N : ℕ)







set_option maxHeartbeats 2500000 in
theorem edgePower (K : DerivedCategory (Sheaf ((aff k (Fin r))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))
    (hn : (2:k) ≠ 0) (q : ℤ)
    (hc : ∀ j : ℤ, q ≤ j → Sheaf.IsConstant ((aff k (Fin r))).smallEtaleTopology
      ((DerivedCategory.homologyFunctor _ j).obj K)) :
    Nonempty (((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).obj ((DerivedCategory.homologyFunctor _ (q + ((2*(r:ℤ))))).obj
      (R(aC k (Fin r))_![(ModuleCat.{1} (AstraPower.R N))].obj K)) ≃
        ((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).obj ((origin k r)^*[(ModuleCat.{1} (AstraPower.R N))].obj ((DerivedCategory.homologyFunctor _ q).obj K))) := by
  let P := R(aC k (Fin r))_![(ModuleCat.{1} (AstraPower.R N))]
  have h := AstraEdge.edge P ((2*(r:ℤ))) (geV k r (AstraPower.R N)) (leV k r (AstraPower.R N)) K q
  have hac : ∀ j : ℤ, q < j → ∀ p : ℤ, p < ((2*(r:ℤ))) →
      IsZero ((DerivedCategory.homologyFunctor _ p).obj
        (P.obj ((sing (AstraPower.R N) _).obj ((DerivedCategory.homologyFunctor _ j).obj K)))) := by
    intro j hj p hp
    obtain ⟨M,⟨e⟩⟩ := (hc j hj.le).mem_essImage
    exact IsZero.of_iso ((topAll k r N hn M).1 p hp) (((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin r))) p).mapIso e.symm)
  obtain ⟨e⟩ := h hac
  obtain ⟨M,⟨u⟩⟩ := (hc q le_rfl).mem_essImage
  obtain ⟨v⟩ := (topAll k r N hn M).2
  let a := ((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).mapIso (e ≪≫ ((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin r))) ((2*(r:ℤ)))).mapIso u.symm)
  let b := ((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).mapIso (((constantSheafCompUpperStarIso (AstraPower.R N) (origin k r)).app M).symm ≪≫
    (origin k r)^*[(ModuleCat.{1} (AstraPower.R N))].mapIso u)
  exact ⟨a.toLinearEquiv.toEquiv.trans (v.trans b.toLinearEquiv.toEquiv)⟩

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompare
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
open AstraGWX GouGWXOnePointSheafComplex AstraPower
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (r N : ℕ)







set_option maxHeartbeats 2500000 in
theorem comparePower (L : ℕ) (hn : (2:k) ≠ 0) (q : ℤ)
    (O : (aff k (Fin L ⊕ Fin r)).Opens) (F : Sheaf (O : Scheme).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))
    (hc : ∀ j : ℤ, q ≤ j → Sheaf.IsConstant ((aff k (Fin r))).smallEtaleTopology
      ((astraH (ModuleCat.{1} (AstraPower.R N)) (pV k L r) j).obj ((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))].obj F))) :
    Nonempty (H_c(pV k L r ≫ aC k (Fin r))[(ModuleCat.{1} (AstraPower.R N))](q+((2*(r:ℤ)))).obj
      ((sing (AstraPower.R N) _).obj ((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))].obj F)) ≃
    H_c(aC k (Fin L))[(ModuleCat.{1} (AstraPower.R N))](q).obj
      ((sing (AstraPower.R N) _).obj (((zeroMap k L r ⁻¹ᵁ O).ι)_!open[(ModuleCat.{1} (AstraPower.R N))].obj ((zeroMap k L r ∣_ O)^*[(ModuleCat.{1} (AstraPower.R N))].obj F)))) := by
  let M := (sing (AstraPower.R N) _).obj ((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))].obj F)
  let T := R(pV k L r)_![(ModuleCat.{1} (AstraPower.R N))].obj M
  obtain ⟨e⟩ := edgePower k r N T hn q hc
  obtain ⟨c⟩ := nonempty_iso_rightDerivedLowerShriek_comp (AstraPower.R N) (pV k L r) (aC k (Fin r))
  let i := pointAny k (AstraPower.R N) (pV k L r ≫ aC k (Fin r)) (q+((2*(r:ℤ)))) ((O.ι)_!open[(ModuleCat.{1} (AstraPower.R N))].obj F) ≪≫
    ((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).mapIso ((DerivedCategory.homologyFunctor _ (q+((2*(r:ℤ))))).mapIso (c.app M))
  let u := ((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).mapIso (zeroAny k L r (AstraPower.R N) O F q) ≪≫ (pointAny k (AstraPower.R N) (aC k (Fin L)) q _).symm
  exact ⟨i.toLinearEquiv.toEquiv.trans (e.trans u.toLinearEquiv.toEquiv)⟩

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraApply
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


set_option maxHeartbeats 600000 in
abbrev FiniteComparison (q : ℤ) (P : (aff k (Fin L ⊕ Fin r)).Opens)
    (F : Sheaf (P : Scheme).smallEtaleTopology (AstraPower.A N)) : Prop :=
    Nonempty (H_c(pV k L r ≫ aC k (Fin r))[(AstraPower.A N)](q+2*(r:ℤ)).obj
      ((sing (R N) _).obj ((P.ι)_!open[(AstraPower.A N)].obj F)) ≃
    H_c(aC k (Fin L))[(AstraPower.A N)](q).obj
      ((sing (R N) _).obj (((zeroMap k L r ⁻¹ᵁ P).ι)_!open[(AstraPower.A N)].obj ((zeroMap k L r ∣_ P)^*[(AstraPower.A N)].obj F))))
set_option maxHeartbeats 600000 in
theorem baseFinite (hK : 2*(K+2) ≤ L)
    (hn : (2:k) ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (q : ℤ) (hq : 2*(L:ℤ)-(K+1:ℕ)+2 ≤ q) :

    FiniteComparison k L r N q (W (L,r) a b D hs hb hdeg hD) (𝟙_ _) := by
  exact comparePower k r N L hn q (W (L,r) a b D hs hb hdeg hD) (𝟙_ _) (fun j hj =>
    basePower k L r K a b D hs hb hdeg hD N hK hn hcop j (by omega))
set_option maxHeartbeats 600000 in
theorem doubleFinite (hK : 2*(K+2) ≤ L)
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

    FiniteComparison k L r N q (W (L,r) a b D hs hb hdeg hD) ((f)_*[(AstraPower.A N)].obj (𝟙_ _)) := by
  exact comparePower k r N L hn q (W (L,r) a b D hs hb hdeg hD) ((f)_*[(AstraPower.A N)].obj (𝟙_ _)) (fun j hj =>
    doublePower k L r K a b D hs hb hdeg hD N hK hn hcop f g hg hsq hne htrans hfree j (by omega))


end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraRank
section
section
open scoped Padic ZeroObject AlgebraicGeometry.Etale CategoryTheory.MonoidalCategory CategoryTheory.Functor
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open Polynomial AstraGWX GouGWXOnePointSheafComplex AstraPower
namespace AstraUCT
noncomputable section

set_option maxHeartbeats 1800000 in
structure Realizes (X : ℕ → Type 1) where
  A : Tower
  B : Tower
  seq : ∀ m, 0 < m → Pair A B m
  equiv : ∀ n, Nonempty (A.H (n+1) ≃ X n)
set_option maxHeartbeats 1800000 in
abbrev rk {X : ℕ → Type 1} (S : Realizes X) := Module.finrank ℤ_[2] S.A.M
set_option maxHeartbeats 1800000 in
theorem compareRank {X Y : ℕ → Type 1} (S : Realizes X) (T : Realizes Y)
    (e : ∀ n, Nonempty (X n ≃ Y n)) : rk S = rk T := by
  obtain ⟨u⟩ := fromPairs S.seq
  obtain ⟨v⟩ := fromPairs T.seq
  apply sameRank u v
  intro m hm
  cases m with
  | zero => omega
  | succ n => exact ⟨(S.equiv n).some.trans ((e n).some.trans (T.equiv n).some.symm)⟩
open AstraHermite
variable (k : Type) [Field k] [IsAlgClosed k] (L r : ℕ) (q : ℤ)
    (P : (aff k (Fin L ⊕ Fin r)).Opens)
    (F : ∀ N : ℕ, Sheaf (P : Scheme).smallEtaleTopology (A N))
set_option maxHeartbeats 1800000 in
abbrev WH (N : ℕ) : Type 1 := H_c(pV k L r ≫ aC k (Fin r))[A N](q+2*(r:ℤ)).obj
      ((sing (R N) _).obj ((P.ι)_!open[A N].obj (F N)))
set_option maxHeartbeats 1800000 in
abbrev UH (N : ℕ) : Type 1 := H_c(aC k (Fin L))[A N](q).obj
      ((sing (R N) _).obj (((zeroMap k L r ⁻¹ᵁ P).ι)_!open[A N].obj ((zeroMap k L r ∣_ P)^*[A N].obj (F N))))
set_option maxHeartbeats 1800000 in
theorem rankWU (S : Realizes (WH k L r q P F)) (T : Realizes (UH k L r q P F))
    (e : ∀ N, FiniteComparison k L r N q P (F N)) : rk S = rk T :=
  compareRank S T e

end
end AstraUCT

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHcRes
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower
namespace AstraMod
noncomputable section

variable (N : ℕ)
set_option maxHeartbeats 2100000 in
abbrev res (X : Scheme) := Sheaf.restrictScalars X.smallEtaleTopology (AstraMod.φ (N+1))
set_option maxHeartbeats 2100000 in
abbrev rM := ModuleCat.restrictScalars.{1} (AstraMod.φ (N+1))
set_option maxHeartbeats 2100000 in
abbrev AZ := ModuleCat.{1} I
set_option maxHeartbeats 2100000 in
def resΓ (Y : Scheme) (M : Sheaf Y.smallEtaleTopology (A N)) :
    (rM N).obj ((Sheaf.Γ Y.smallEtaleTopology (A N)).obj M) ≅
    (Sheaf.Γ Y.smallEtaleTopology AZ).obj ((res N Y).obj M) :=
  (rM N).mapIso ((Sheaf.ΓNatIsoSheafSections Y.smallEtaleTopology (A N) terminalIsTerminal).app M) ≪≫
    ((Sheaf.ΓNatIsoSheafSections Y.smallEtaleTopology AZ terminalIsTerminal).app ((res N Y).obj M)).symm
set_option maxHeartbeats 2100000 in
def bare (X : Scheme) : (res N X).obj (𝟙_ _) ≅ CF I X (C (N+1)) := by
  have : X.smallEtaleTopology.PreservesSheafification (rM N) :=
    Sheaf.preservesSheafification_of_adjunction _ (ModuleCat.restrictCoextendScalarsAdj.{1,1,1} (AstraMod.φ (N+1)))
  exact (res N X).mapIso (unitConst (R N) X) ≪≫
    (constantCommuteCompose X.smallEtaleTopology (rM N)).app _
set_option maxHeartbeats 2100000 in
def push {X Y : Scheme} (f : X ⟶ Y) :
    (res N Y).obj ((f)_*[A N].obj (𝟙_ _)) ≅
    (f)_*[AZ].obj (CF I X (C (N+1))) :=
  (Etale.lowerStarCompRestrictScalarsIso (AstraMod.φ (N+1)) f).app _ ≪≫ (f)_*[AZ].mapIso (bare N X)
set_option maxHeartbeats 2100000 in
def pull {X Y : Scheme} (g : X ⟶ Y) {F : Sheaf Y.smallEtaleTopology (A N)}
    {M : Sheaf Y.smallEtaleTopology AZ} (e : (res N Y).obj F ≅ M) :
    (res N X).obj ((g)^*[A N].obj F) ≅ (g)^*[AZ].obj M :=
  ((upperStarRestrictScalarsIso (AstraMod.φ (N+1)) g).app _).symm ≪≫ (g)^*[AZ].mapIso e
set_option maxHeartbeats 2100000 in
def opn {X Y : Scheme} (j : X ⟶ Y) [IsOpenImmersion j] {F : Sheaf X.smallEtaleTopology (A N)}
    {M : Sheaf X.smallEtaleTopology AZ} (e : (res N X).obj F ≅ M) :
    (res N Y).obj ((j)_!open[A N].obj F) ≅ (j)_!open[AZ].obj M :=
  ((AstraGWX.openImmersionLowerShriekRestrictScalarsIso (AstraMod.φ (N+1)) j).app _).symm ≪≫ (j)_!open[AZ].mapIso e
set_option maxHeartbeats 2100000 in
def resHc (k : Type) [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k))
    [HasCompactification f] (q : ℤ) {F : Sheaf X.smallEtaleTopology (A N)}
    {M : Sheaf X.smallEtaleTopology AZ} (e : (res N X).obj F ≅ M) :
    (rM N).obj (H_c(f)[A N](q).obj ((sing (R N) _).obj F)) ≅
      (Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ).obj ((astraH AZ f q).obj M) :=
  (rM N).mapIso (pointAny k (R N) f q F) ≪≫
    resΓ N _ _ ≪≫ (Sheaf.Γ _ AZ).mapIso
      (resH (AstraMod.φ (N+1)) f F q ≪≫ (astraH AZ f q).mapIso e)





end
end AstraMod

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraRealize
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT
namespace AstraMod
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k))
  [HasCompactification f] (q : ℤ)
  (U : AZ ⥤ Sheaf X.smallEtaleTopology AZ) [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (F : ∀ n, Sheaf X.smallEtaleTopology (A n))
set_option maxHeartbeats 2200000 in
abbrev actual (n : ℕ) : Type 1 := H_c(f)[A n](q).obj ((sing (R n) _).obj (F n))


set_option maxHeartbeats 2200000 in
def realizeHc (h : Finite (actual k f q F 0)) (h' : Finite (actual k f (q+1) F 0))
    (e : ∀ n, (res n X).obj (F n) ≅ U.obj (C (n+1))) :
    Realizes (actual k f q F) := by
  let J := (Spec (.of k)).smallEtaleTopology
  let D := (constantSheaf J AZ).asEquivalence
  have : PreservesFiniteColimits ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) := preservesFiniteColimits_of_natIso
    (D.toAdjunction.rightAdjointUniq (constantSheafΓAdj J AZ))
  let u (j : ℤ) (n : ℕ) : actual k f j F n ≃ (coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) j).obj (C (n+1)) :=
    (resHc n k f j (e n)).toLinearEquiv.toEquiv
  have a : Finite ((coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) q).obj (C 1)) := Finite.of_equiv _ (u q 0)
  have b : Finite ((coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) (q+1)).obj (C 1)) := Finite.of_equiv _ (u (q+1) 0)
  have := finite_layers (coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) q) a (e₂ U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) q 1)
  have := finite_layers (coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) (q+1)) b (e₂ U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) (q+1) 1)
  exact ⟨T (coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) q),T (coho U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) (q+1)),
    fun m _ => pairs U ((R(f)_![AZ])) ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology AZ)) q m,fun n => ⟨(u q n).symm⟩⟩

end
end AstraMod

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFamily
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT
namespace AstraMod
noncomputable section

set_option maxHeartbeats 1900000 in
structure Family (X : Scheme) where
  U : AZ ⥤ Sheaf X.smallEtaleTopology AZ
  [add : U.Additive]
  [lim : PreservesFiniteLimits U]
  [col : PreservesFiniteColimits U]
  F : ∀ n, Sheaf X.smallEtaleTopology (A n)
  e : ∀ n, (res n X).obj (F n) ≅ U.obj (C (n+1))
instance {Xg : Scheme} (fg : Family Xg) : fg.U.Additive := fg.add
instance {Xg : Scheme} (fg : Family Xg) : PreservesFiniteLimits fg.U := fg.lim
instance {Xg : Scheme} (fg : Family Xg) : PreservesFiniteColimits fg.U := fg.col
namespace Family
set_option maxHeartbeats 1900000 in
def unit (X : Scheme) : Family X := by
  let J := X.smallEtaleTopology
  let U := constantSheaf J AZ
  have : PreservesFiniteLimits U := comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have : PreservesFiniteColimits U := comp_preservesFiniteColimits (Functor.const _) (presheafToSheaf _ _)
  exact { U := U, F := fun n => 𝟙_ _, e := fun n => bare n X }
variable {X Y : Scheme}
set_option maxHeartbeats 1900000 in
def cover (f : X ⟶ Y) [IsFinite f] : Family Y := by
  let U := constantSheaf X.smallEtaleTopology AZ
  have : PreservesFiniteLimits U := comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have : PreservesFiniteColimits U := comp_preservesFiniteColimits (Functor.const _) (presheafToSheaf _ _)
  exact { U := U ⋙ (f)_*[AZ], F := fun n => (f)_*[A n].obj (𝟙_ _), e := fun n => push n f }
set_option maxHeartbeats 1900000 in
def pre (g : X ⟶ Y) (E : Family Y) : Family X :=
  { U := E.U ⋙ (g)^*[AZ], F := fun n => (g)^*[A n].obj (E.F n), e := fun n => pull n g (E.e n) }
set_option maxHeartbeats 1900000 in
def post (j : X ⟶ Y) [IsOpenImmersion j] (E : Family X) : Family Y :=
  { U := E.U ⋙ (j)_!open[AZ], F := fun n => (j)_!open[A n].obj (E.F n), e := fun n => opn n j (E.e n) }
variable (k : Type) [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k)) [HasCompactification f] (q : ℤ)
set_option maxHeartbeats 1900000 in
abbrev Small (E : Family X) := Finite (actual k f q E.F 0) ∧ Finite (actual k f (q+1) E.F 0)
set_option maxHeartbeats 1900000 in
def realize (E : Family X) (h : Small k f q E) : Realizes (actual k f q E.F) :=
  realizeHc k f q E.U E.F h.1 h.2 E.e


end Family
end
end AstraMod

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTransfer
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT
namespace AstraMod.Family
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r : ℕ)
    (P : (aff k (Fin L ⊕ Fin r)).Opens) (E : Family (P : Scheme)) (q : ℤ)
set_option maxHeartbeats 1800000 in
abbrev tot := post P.ι E
set_option maxHeartbeats 1800000 in
abbrev slice := post (zeroMap k L r ⁻¹ᵁ P).ι (pre (zeroMap k L r ∣_ P) E)
set_option maxHeartbeats 1800000 in
abbrev SmallW := Small k (pV k L r ≫ aC k (Fin r)) (q+2*(r:ℤ)) (tot k L r P E)
set_option maxHeartbeats 1800000 in
abbrev SmallU := Small k (aC k (Fin L)) q (slice k L r P E)
set_option maxHeartbeats 1800000 in
abbrev rwk (h : SmallW k L r P E q) := rk (realize k (pV k L r ≫ aC k (Fin r))
    (q+2*(r:ℤ)) (tot k L r P E) h)
set_option maxHeartbeats 1800000 in
abbrev ruk (h : SmallU k L r P E q) := rk (realize k (aC k (Fin L)) q (slice k L r P E) h)
set_option maxHeartbeats 1800000 in
theorem transfer (e : ∀ N j, q ≤ j → FiniteComparison k L r N j P (E.F N))
    (h : SmallU k L r P E q) :
    ∃ w : SmallW k L r P E q, rwk k L r P E q w = ruk k L r P E q h := by
  have h₀ : Finite (UH k L r q P E.F 0) := h.1
  have h₁ : Finite (UH k L r (q+1) P E.F 0) := h.2
  have a : Finite (WH k L r q P E.F 0) :=
    Finite.of_equiv (UH k L r q P E.F 0) (e 0 q le_rfl).some.symm
  have b : Finite (WH k L r (q+1) P E.F 0) :=
    Finite.of_equiv (UH k L r (q+1) P E.F 0) (e 0 (q+1) (by omega)).some.symm
  have w : SmallW k L r P E q := by
    refine ⟨a,?_⟩
    rw [show q+2*(r:ℤ)+1=q+1+2*(r:ℤ) by omega]
    exact b
  exact ⟨w,rankWU k L r q P E.F (realize k (pV k L r ≫ aC k (Fin r)) (q+2*(r:ℤ)) (tot k L r P E) w) (realize k (aC k (Fin L)) q (slice k L r P E) h) (fun N => e N q le_rfl)⟩

end
end AstraMod.Family

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraWUQ
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT
namespace AstraMod.Family
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r : ℕ)
    (P : (aff k (Fin L ⊕ Fin r)).Opens) (E : Family (P : Scheme)) (q : ℤ)
open scoped Padic TensorProduct
set_option maxHeartbeats 1800000 in
abbrev rationalDim {X : ℕ → Type 1} (S : Realizes X) :=
  Module.finrank ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] S.A.M)
set_option maxHeartbeats 1800000 in
abbrev bW (h : SmallW k L r P E q) := rationalDim (realize k (pV k L r ≫ aC k (Fin r))
    (q+2*(r:ℤ)) (tot k L r P E) h)
set_option maxHeartbeats 1800000 in
abbrev bU (h : SmallU k L r P E q) := rationalDim (realize k (aC k (Fin L)) q (slice k L r P E) h)
set_option maxHeartbeats 1800000 in
theorem rationalTransfer (e : ∀ N j, q ≤ j → FiniteComparison k L r N j P (E.F N))
    (h : SmallU k L r P E q) :
    ∃ w : SmallW k L r P E q, bW k L r P E q w = bU k L r P E q h := by
  obtain ⟨w,a⟩ := transfer k L r P E q e h
  refine ⟨w,?_⟩
  unfold bW bU rationalDim
  rw [AstraUCT.rational,AstraUCT.rational]
  exact a
open Polynomial
variable (K : ℕ) {s : ℕ}
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)

set_option maxHeartbeats 1800000 in
theorem baseRational (hK : 2*(K+2) ≤ L)
    (hn : (2:k) ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (q : ℤ) (hq : 2*(L:ℤ)-(K+1:ℕ)+2 ≤ q) (h : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q) :
    ∃ w : SmallW k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q, bW k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q w = bU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q h := by
  exact rationalTransfer k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q (fun n j hj =>
    baseFinite k L r K a b D hs hb hdeg hD n hK hn hcop j (by omega)) h
set_option maxHeartbeats 1800000 in
theorem doubleRational (hK : 2*(K+2) ≤ L)
    (hn : (2:k) ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    {U : Scheme} (f : U ⟶ ((W (L,r) a b D hs hb hdeg hD) : Scheme)) [IsFinite f]
 (g : U ⟶ U) [IsFinite g]
    (hg : g ≫ f = f)
    (hsq : g ≫ g = 𝟙 _)
    (hne : ∀ x : ((W (L,r) a b D hs hb hdeg hD) : Scheme), Nonempty (Scheme.Hom.GeometricFiber f (((W (L,r) a b D hs hb hdeg hD) : Scheme).algClosurePoint x)))
    (htrans : ∀ (x : ((W (L,r) a b D hs hb hdeg hD) : Scheme)) (u v : Scheme.Hom.GeometricFiber f (((W (L,r) a b D hs hb hdeg hD) : Scheme).algClosurePoint x)),
      v = u ∨ v.1 = u.1 ≫ g)
    (hfree : ∀ (x : ((W (L,r) a b D hs hb hdeg hD) : Scheme)) (u : Scheme.Hom.GeometricFiber f (((W (L,r) a b D hs hb hdeg hD) : Scheme).algClosurePoint x)), u.1 ≠ u.1 ≫ g)
    (q : ℤ) (hq : 2*(L:ℤ)-(K+1:ℕ)+2 ≤ q) (h : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (cover f) q) :
    ∃ w : SmallW k L r (W (L,r) a b D hs hb hdeg hD) (cover f) q, bW k L r (W (L,r) a b D hs hb hdeg hD) (cover f) q w = bU k L r (W (L,r) a b D hs hb hdeg hD) (cover f) q h := by
  exact rationalTransfer k L r (W (L,r) a b D hs hb hdeg hD) (cover f) q (fun n j hj =>
    doubleFinite k L r K a b D hs hb hdeg hD n hK hn hcop f g hg hsq hne htrans hfree j (by omega)) h


end
end AstraMod.Family

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiniteCover
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT
namespace AstraMod.Family
noncomputable section

set_option maxHeartbeats 1700000 in
theorem finiteMid0 {X Y Z : A 0} [Finite X] [Finite Z] (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Function.Exact f g) : Finite Y := by
  classical
  choose t ht using fun z : Set.range g => z.property
  apply Finite.of_surjective (fun a : X × Set.range g => f a.1 + t a.2)
  intro y
  let z : Set.range g := ⟨g y,y,rfl⟩
  obtain ⟨x,hx⟩ := (h (y - t z)).mp (by rw [map_sub,ht,sub_eq_zero])
  exact ⟨(x,z),by change f x + t z = y;rw [hx,sub_add_cancel]⟩

variable (k : Type) [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k))
    [HasCompactification f] (q : ℤ)
set_option maxHeartbeats 1700000 in
abbrev H0 (E : Sheaf X.smallEtaleTopology (A 0)) : Type 1 :=
    H_c(f)[A 0](q).obj ((sing (R 0) _).obj E)
set_option maxHeartbeats 1700000 in
theorem finiteSES (S : ShortComplex (Sheaf X.smallEtaleTopology (A 0))) (hs : S.ShortExact)
    (h : Finite (H0 k f q S.X₁)) (h' : Finite (H0 k f q S.X₃)) :
    Finite (H0 k f q S.X₂) := by
  let J := (Spec (.of k)).smallEtaleTopology
  let G := Sheaf.Γ J (A 0)
  let D := (constantSheaf J (A 0)).asEquivalence
  have : PreservesFiniteColimits G := preservesFiniteColimits_of_natIso
    (D.toAdjunction.rightAdjointUniq (constantSheafΓAdj J (A 0)))
  let u (E : Sheaf X.smallEtaleTopology (A 0)) :
      H0 k f q E ≃ G.obj ((astraH (A 0) f q).obj E) :=
    (pointAny k (R 0) f q E).toLinearEquiv.toEquiv
  have : Finite (G.obj ((astraH (A 0) f q).obj S.X₁)) := Finite.of_equiv _ (u S.X₁)
  have : Finite (G.obj ((astraH (A 0) f q).obj S.X₃)) := Finite.of_equiv _ (u S.X₃)
  obtain ⟨a,b,c,d,ab,bc,cd,l,m,r⟩ := astraCenter (A 0) f hs q
  have := finiteMid0 (G.map b) (G.map c)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (m.map G))
  exact Finite.of_equiv _ (u S.X₂).symm

end
end AstraMod.Family

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSmallCover
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraUCT
namespace AstraMod.Family
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (L r : ℕ)
    (P : (aff k (Fin L ⊕ Fin r)).Opens) (q : ℤ)
set_option maxHeartbeats 1900000 in
theorem smallCover {U : Scheme} (f : U ⟶ (P : Scheme)) [IsFinite f]
    (g : U ⟶ U) [IsFinite g] (hg : g ≫ f = f) (hsq : g ≫ g = 𝟙 _)
    (hne : ∀ x : (P : Scheme), Nonempty (Scheme.Hom.GeometricFiber f ((P : Scheme).algClosurePoint x)))
    (htrans : ∀ (x : (P : Scheme)) (u v : Scheme.Hom.GeometricFiber f ((P : Scheme).algClosurePoint x)),
      v = u ∨ v.1 = u.1 ≫ g)
    (hfree : ∀ (x : (P : Scheme)) (u : Scheme.Hom.GeometricFiber f ((P : Scheme).algClosurePoint x)), u.1 ≠ u.1 ≫ g)
    (h : SmallU k L r P (unit (P : Scheme)) q) : SmallU k L r P (cover f) q := by
  obtain ⟨tr,z,hx⟩ := AstraTrace.doubleSES f g hg hsq hne htrans hfree
  let Z := (zeroMap k L r ∣_ P)^*[A 0]
  let J := ((zeroMap k L r ⁻¹ᵁ P).ι)_!open[A 0]
  have ht := (hx.map_of_exact Z).map_of_exact J
  exact ⟨finiteSES k (aC k (Fin L)) q _ ht h.1 h.1,
    finiteSES k (aC k (Fin L)) (q+1) _ ht h.2 h.2⟩

end
end AstraMod.Family

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGWXQ
section
section
open CategoryTheory AlgebraicGeometry
open AstraGWX Polynomial AstraHermite AstraMod AstraMod.Family
namespace AstraK2
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)





set_option maxHeartbeats 1800000 in
theorem gwxFree (hn : (2:k) ≠ 0) (x : ((W (L,r) a b D hs hb hdeg hD) : Scheme))
    (u : Scheme.Hom.GeometricFiber (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (((W (L,r) a b D hs hb hdeg hD) : Scheme).algClosurePoint x)) : u.1 ≠ u.1 ≫ (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) := by
  classical
  let K := AlgebraicClosure (((W (L,r) a b D hs hb hdeg hD) : Scheme).residueField x)
  let y := ((W (L,r) a b D hs hb hdeg hD) : Scheme).algClosurePoint x
  have h2 : (2:K) ≠ 0 := by
    simpa only [map_ofNat] using (gouGuard_AstraGmH_map_ne_zero ((ev (y ≫ (((W (L,r) a b D hs hb hdeg hD)).ι))).comp MvPolynomial.C)).mpr hn
  have hv := nonzero L r a b D hs hb hdeg hD (y ≫ (((W (L,r) a b D hs hb hdeg hD)).ι)) (IsLocalRing.closedPoint K)
    (show ((((W (L,r) a b D hs hb hdeg hD)).ι)) (y (IsLocalRing.closedPoint K)) ∈ (W (L,r) a b D hs hb hdeg hD) from (y (IsLocalRing.closedPoint K)).property)
  exact freeDeck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) y h2 hv u
set_option maxHeartbeats 1800000 in
theorem gwxRational (K : ℕ) (hK : 2*(K+2) ≤ L)
    (hn : (2:k) ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (q : ℤ) (hq : 2*(L:ℤ)-(K+1:ℕ)+2 ≤ q)
    (h : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q) :
    ∃ (c : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q) (w : SmallW k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q)
      (v : SmallW k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q),
      (bU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q c : ℤ) - bU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q h =
      (bW k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q w : ℤ) - bW k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q v := by
  have hf := gwxFree L r a b D hs hb hdeg hD hn
  have c := smallCover k L r (W (L,r) a b D hs hb hdeg hD) q (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckSq (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))
    (fun x => inhabited (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) (fun x => transitive (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) hf h
  obtain ⟨w,hw⟩ := doubleRational k L r K a b D hs hb hdeg hD hK hn hcop (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deck (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckπ (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι)) (deckSq (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))
    (fun x => inhabited (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) (fun x => transitive (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι) _) hf q hq c
  obtain ⟨v,hv⟩ := baseRational k L r K a b D hs hb hdeg hD hK hn hcop q hq h
  exact ⟨c,w,v,by rw [hw,hv]⟩

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiniteProper
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraPower AstraMod AstraMod.Family
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k]



set_option maxHeartbeats 1900000 in
theorem finiteByProper (Λ : Type 1) [CommRing Λ] [Finite Λ]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [HasCompactification f]
    (hc : HasConstructibleDirectImages Λ (HasCompactification.compactification f).g)
    (E : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) [Scheme.IsConstructibleSheaf E]
    (q : ℤ) :
    Finite ((H_c(f)[ModuleCat.{1} Λ](q)).obj ((sing Λ X).obj E)) := by
  let c := HasCompactification.compactification f
  have : IsLocallyNoetherian c.Z := LocallyOfFiniteType.isLocallyNoetherian c.g
  let J := (c.i)_!open[ModuleCat.{1} Λ]
  let P := R((c.g)_*[ModuleCat.{1} Λ])
  let M := (DerivedCategory.homologyFunctor _ q).obj (P.obj ((sing Λ _).obj (J.obj E)))
  have : Scheme.IsConstructibleSheaf M :=
    hc (J.obj E) (Scheme.IsConstructibleSheaf.openImmersionLowerShriek_of_quasiCompact c.i E) q
  have := finite_Γ_of_isConstructibleSheaf M
  let G := Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} Λ)
  have : Finite (G.obj M) := Module.finite_of_finite Λ
  let i : (astraH (ModuleCat.{1} Λ) f q).obj E ≅ M :=
    (DerivedCategory.homologyFunctor _ q).mapIso
      (P.mapIso ((J.mapDerivedCategorySingleFunctor 0).app E))
  exact Finite.of_equiv _ (pointAny k Λ f q E ≪≫ G.mapIso i).symm.toLinearEquiv.toEquiv

omit [IsAlgClosed k] in
set_option maxHeartbeats 1900000 in
theorem powerExponent (hn : (2:k) ≠ 0) (n : ℕ) :
    HasInvertibleExponent (AstraPower.R n) (Spec (.of k)) := by
  refine ⟨2^(n+1), by positivity, CharP.cast_eq_zero _ _, ?_⟩
  have h : ((2^(n+1) : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_ne_zero _ hn
  simpa only [map_natCast] using (Ne.isUnit h).map (Scheme.ΓSpecIso (.of k)).inv.hom

variable (L r : ℕ) (P : (aff k (Fin L ⊕ Fin r)).Opens)
omit [IsAlgClosed k] in
set_option maxHeartbeats 1900000 in
theorem sliceConstructible (n : ℕ) :
    Scheme.IsConstructibleSheaf ((slice k L r P (unit (P : Scheme))).F n) := by
  have : LocallyOfFiniteType (aC k (Fin L)) := ftC k _
  have : IsLocallyNoetherian (aff k (Fin L)) := LocallyOfFiniteType.isLocallyNoetherian (aC k (Fin L))
  let G := (zeroMap k L r ∣_ P)^*[A n]
  let U := (𝟙_ (Sheaf (P : Scheme).smallEtaleTopology (A n)))
  have : Scheme.IsConstructibleSheaf (G.obj U) := Scheme.IsConstructibleSheaf.upperStar _ U
  exact Scheme.IsConstructibleSheaf.openImmersionLowerShriek_of_quasiCompact
    (zeroMap k L r ⁻¹ᵁ P).ι (G.obj U)



end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSmallU
section
section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Etale
open AstraGWX AstraHermite AstraPower AstraMod AstraMod.Family Polynomial
namespace AstraK2
noncomputable section

section finite
variable (k : Type) [Field k] [IsAlgClosed k] (L r : ℕ) (P : (aff k (Fin L ⊕ Fin r)).Opens)


set_option maxHeartbeats 1900000 in
theorem finiteSlice (hn : (2:k) ≠ 0) (q : ℤ) (n : ℕ) :
    Finite (actual k (aC k (Fin L)) q (slice k L r P (unit (P : Scheme))).F n) := by
  have := powerExponent k hn n
  have := sliceConstructible k L r P n
  exact finiteByProper k (AstraPower.R n) (aC k (Fin L))
    (hasConstructibleDirectImages_of_isProper (𝟙 (Spec (.of k))) _)
    ((slice k L r P (unit (P : Scheme))).F n) q

set_option maxHeartbeats 1900000 in
theorem smallU (hn : (2:k) ≠ 0) (q : ℤ) :
    SmallU k L r P (unit (P : Scheme)) q :=
  ⟨finiteSlice k L r P hn q 0, finiteSlice k L r P hn (q+1) 0⟩


end finite

variable {k : Type} [Field k] [IsAlgClosed k] (L r : ℕ)
    {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hdeg : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)






set_option maxHeartbeats 1900000 in
theorem gwxRationalFinite (K : ℕ) (hK : 2*(K+2) ≤ L)
    (hn : (2:k) ≠ 0) (hcop : ∀ t : Fin s, IsCoprime (a t) (b t))
    (q : ℤ) (hq : 2*(L:ℤ)-(K+1:ℕ)+2 ≤ q) :
    ∃ (h : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q)
      (c : SmallU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q) (w : SmallW k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q)
      (v : SmallW k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q),
      (bU k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q c : ℤ) - bU k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q h =
      (bW k L r (W (L,r) a b D hs hb hdeg hD) (cover (π (disc L r a b) (((W (L,r) a b D hs hb hdeg hD)).ι))) q w : ℤ) - bW k L r (W (L,r) a b D hs hb hdeg hD) (unit ((W (L,r) a b D hs hb hdeg hD) : Scheme)) q v :=
  ⟨smallU k L r (W (L,r) a b D hs hb hdeg hD) hn q,
    gwxRational L r a b D hs hb hdeg hD K hK hn hcop q hq (smallU k L r (W (L,r) a b D hs hb hdeg hD) hn q)⟩

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTopTwo
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
open AstraGWX GouGWXOnePointSheafComplex AstraPower
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (r N : ℕ)







set_option maxHeartbeats 2500000 in
abbrev tc := constantSheaf ((aff k (Fin r))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)) ⋙ ((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin r))) ((2*(r:ℤ)))) ⋙ (Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))
set_option maxHeartbeats 2500000 in
theorem topRegular (hn : (2:k) ≠ 0) (M : (ModuleCat.{1} (AstraPower.R N))) : Nonempty ((tc k r N).obj M ≃ M) := by
  let J := ((Spec (.of k))).smallEtaleTopology
  let T := constantSheaf J (ModuleCat.{1} (AstraPower.R N))
  let e := (T.asEquivalence.toAdjunction.rightAdjointUniq (constantSheafΓAdj J (ModuleCat.{1} (AstraPower.R N))))
  obtain ⟨u⟩ := (topAll k r N hn M).2
  exact ⟨u.trans ((e.symm.app (T.obj M)) ≪≫ T.asEquivalence.unitIso.symm.app M).toLinearEquiv.toEquiv⟩
set_option maxHeartbeats 2500000 in
lemma ad : (tc k r N).Additive := by
  let U := constantSheaf ((aff k (Fin r))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))
  have : PreservesFiniteLimits U := comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have : U.Additive := Functor.additive_of_preserves_binary_products U
  have : ((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).Additive := Functor.additive_of_preserves_binary_products _
  have : ((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin r))) ((2*(r:ℤ)))).Additive := by unfold astraH; infer_instance
  exact inferInstanceAs (U ⋙ ((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin r))) ((2*(r:ℤ)))) ⋙ (Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))).Additive
universe gouIAstraTopTwo0u gouIAstraTopTwo0v
noncomputable local instance (coeff : Type gouIAstraTopTwo0v) [Category.{gouIAstraTopTwo0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraTopTwo0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraTopTwo0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg
noncomputable local instance (coeff : Type gouIAstraTopTwo0v) [Category.{gouIAstraTopTwo0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraTopTwo0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraTopTwo0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance (coeff : Type gouIAstraTopTwo0v) [Category.{gouIAstraTopTwo0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraTopTwo0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraTopTwo0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).IsTriangulated :=
  astraRStarTriangulated coeff fg
noncomputable local instance (coeff : Type gouIAstraTopTwo0v) [Category.{gouIAstraTopTwo0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraTopTwo0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraTopTwo0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).IsTriangulated :=
  astraRShriekTriangulated coeff fg
set_option maxHeartbeats 2500000 in
theorem topLeft (hn : (2:k) ≠ 0) : PreservesFiniteLimits (tc k r N) := by
  have := ad k r N
  apply ((Functor.preservesFiniteLimits_tfae (tc k r N)).out 1 4).mp
  intro S h
  let U := constantSheaf ((aff k (Fin r))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))
  let J := ((Spec (.of k))).smallEtaleTopology
  let T := constantSheaf J (ModuleCat.{1} (AstraPower.R N))
  have : PreservesFiniteLimits U := comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have : PreservesFiniteColimits U := comp_preservesFiniteColimits (Functor.const _) (presheafToSheaf _ _)
  have : PreservesFiniteLimits T := comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have : PreservesFiniteColimits T := comp_preservesFiniteColimits (Functor.const _) (presheafToSheaf _ _)
  have : PreservesFiniteColimits ((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N)))) := preservesFiniteColimits_of_natIso
    (T.asEquivalence.toAdjunction.rightAdjointUniq (constantSheafΓAdj J (ModuleCat.{1} (AstraPower.R N))))
  let f := aC k (Fin r)
  let Hs := h.map_of_exact U
  let D := (R(f)_![(ModuleCat.{1} (AstraPower.R N))]).mapTriangle.obj Hs.singleTriangle
  have ht := (R(f)_![(ModuleCat.{1} (AstraPower.R N))]).map_distinguished _ Hs.singleTriangle_distinguished
  have a := DerivedCategory.HomologySequence.exact₁ _ ht (((2*(r:ℤ)))-1) ((2*(r:ℤ))) (by omega)
  have b := DerivedCategory.HomologySequence.exact₂ _ ht ((2*(r:ℤ)))
  have c := DerivedCategory.HomologySequence.exact₃ _ ht ((2*(r:ℤ))) (((2*(r:ℤ)))+1) rfl
  let K := (sing (AstraPower.R N) (aff k (Fin r))).obj (U.obj S.X₁)
  have := leV k r (AstraPower.R N) K 0 (by infer_instance)
  have z : IsZero (((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin r))) (((2*(r:ℤ)))+1)).obj (U.obj S.X₁)) :=
    DerivedCategory.isZero_of_isLE _ (0+((2*(r:ℤ)))) (((2*(r:ℤ)))+1) (by omega)
  have hs := ShortComplex.ShortExact.mk' b
    (a.mono_g (((topAll k r N hn S.X₃).1 (((2*(r:ℤ)))-1) (by omega)).eq_of_src _ _)) (c.epi_f (z.eq_of_tgt _ _))
  have e := hs.map_of_exact ((Sheaf.Γ ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))
  exact ⟨e.exact,e.mono_f⟩
set_option maxHeartbeats 2500000 in
theorem topTwo (hn : (2:k) ≠ 0) :
    Nat.card {x : (tc k r N).obj (ModuleCat.of (AstraPower.R N) (AstraPower.R N)) // (2:ℕ) • x = 0} = 2 := by
  have := ad k r N
  have := topLeft k r N hn
  exact AstraPower.twoCard N (tc k r N) (topRegular k r N hn)

end
end AstraHermite

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmH
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraPower
namespace AstraHermite
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (N : ℕ)







variable (b : Spec (.of k) ⟶ aff k (Fin 1)) [IsFinite b] [Mono b] (hb : b ≫ aC k (Fin 1) = 𝟙 _)
set_option maxHeartbeats 1800000 in
abbrev kerH (q : ℤ) := ((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1))) q).obj (kernel (Functor.LaxMonoidal.ε (b)_*[(ModuleCat.{1} (AstraPower.R N))]))
set_option maxHeartbeats 1800000 in
theorem gmHaway (hn : (2:k) ≠ 0) (q : ℤ) (hq : q ≠ 2) : IsZero (((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1))) q).obj (𝟙_ (Sheaf ((aff k (Fin 1))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))) := by
  rcases hq.lt_or_gt with l|g
  · exact IsZero.of_iso ((topAll k 1 N hn _).1 q (by omega)) (((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1))) q).mapIso (unitConst (AstraPower.R N) (aff k (Fin 1))))
  · let K := (sing (AstraPower.R N) (aff k (Fin 1))).obj (𝟙_ (Sheaf ((aff k (Fin 1))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))
    have := leV k 1 (AstraPower.R N) K 0 (by infer_instance)
    exact DerivedCategory.isZero_of_isLE (R(aC k (Fin 1))_![(ModuleCat.{1} (AstraPower.R N))].obj K) (0+2*(1:ℤ)) q (by omega)

include hb in
set_option maxHeartbeats 1800000 in
theorem gmHz : Nonempty (((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1))) 0).obj ((b)_*[(ModuleCat.{1} (AstraPower.R N))].obj (𝟙_ (Sheaf ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))) ≅ (𝟙_ (Sheaf ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))) ∧
    (∀ q, q ≠ 0 → IsZero (((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1))) q).obj ((b)_*[(ModuleCat.{1} (AstraPower.R N))].obj (𝟙_ (Sheaf ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))))) := by
  obtain ⟨e⟩ := pointPush (AstraPower.R N) (aC k (Fin 1)) b hb (𝟙_ (Sheaf ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))
  refine ⟨⟨(DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app (𝟙_ (Sheaf ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))⟩,?_⟩
  intro q hq
  apply IsZero.of_iso _ ((DerivedCategory.homologyFunctor _ q).mapIso e)
  rcases hq.lt_or_gt with l|g
  · exact DerivedCategory.isZero_of_isGE _ 0 q l
  · exact DerivedCategory.isZero_of_isLE _ 0 q g
include hb in
set_option maxHeartbeats 1800000 in
theorem gmH (hn : (2:k) ≠ 0) :
    Nonempty (kerH k N b 1 ≅ (𝟙_ (Sheaf ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))) ∧ Nonempty (kerH k N b 2 ≅ ((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1))) 2).obj (𝟙_ (Sheaf ((aff k (Fin 1))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))) ∧
    ∀ q, q ≠ 1 → q ≠ 2 → IsZero (kerH k N b q) := by
  let d := Functor.LaxMonoidal.ε (b)_*[(ModuleCat.{1} (AstraPower.R N))]
  have : Epi d := closedEpi b (AstraPower.R N)
  let sc := ShortComplex.mk (kernel.ι d) d (kernel.condition d)
  have ses : sc.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel sc (kernelIsKernel d)) inferInstance inferInstance
  obtain ⟨⟨e⟩,z⟩ := gmHz k N b hb
  let c := (b)_*[(ModuleCat.{1} (AstraPower.R N))].obj (𝟙_ (Sheaf ((Spec (.of k))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))
  obtain ⟨⟨e₁⟩,e₂,e₃⟩ := winCases (fun q => ((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1))) q).obj (𝟙_ (Sheaf ((aff k (Fin 1))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R N))))) (fun q => ((astraH (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1))) q).obj c)
    (kerH k N b) (astraFront (ModuleCat.{1} (AstraPower.R N)) (aC k (Fin 1)) ses) (gmHaway k N hn) z
  exact ⟨⟨e₁ ≪≫ e⟩,e₂,e₃⟩

end
end AstraHermite

end
end
