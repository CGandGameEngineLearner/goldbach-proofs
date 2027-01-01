import PointSpectrum
import Component
import Conjectures.GeneralizedRamanujan.TameKummerTower
import Conjectures.GeneralizedRamanujan.CuspidalLocalFactor
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (hr : RationalEval k (twistAction π η) e) (hc : CompactModuloCenter G k (twistAction π η) e)
  (hu : Cuspidal G k (twistAction π η) e) (hz : Λ.subgroup ≤ (twistAction π η).ker)
  (S : BundleOperators k I J Λ B)
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : G.group.localPoints v →* Module.End ℂ W}
  {Q : LocalWD p.frame (localDual B p)}
  {legs : LeviLegFamily C p} {o : NormalizedOrders F}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

open GRPoint WordComparison Conjectures.GeneralizedRamanujan

def EveryLabelTest (ι : PadicAlgCl ℓ ≃+* ℂ) (C : PinnedAction D)
    (K : BundleLevel G.group.adelic) (x : fixedSpace (twistAction π η) K.group) : Prop :=
  ∀ v : Ramanujan.Place F, Nonempty (PlaceLift v) ∧
    (∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (τ : G.group.localPoints v →* End ℂ W), LocalFactor G π v τ) ∧
    ∀ p : PlaceLift v, Nonempty (TameSystem p ℓ) ∧
      ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
        (τ : G.group.localPoints v →* End ℂ W) (hτ : LocalFactor G π v τ)
        (T : WordCenter p B G) (legs : LeviLegFamily C p) (o : NormalizedOrders F)
        (Q : LocalWD p.frame (localDual B p)),
        LeviWordLaws legs o T → LocalInductionGraph legs o τ Q → Q.openOrbit →
        (∀ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz S s →
          ∀ (t : TameSystem p ℓ) P, WDRestriction s p t P → PureZero P) →
        (VectorPower T I J Λ d hr hc hu hz S hτ K x ↔
          ∀ (s : GlobalLabel F ℓ ι B), AppearsSomewhere k I J Λ hr hc hu hz S s →
            ∀ t : TameSystem p ℓ, FullDegreeAgreement d C p s t Q)

theorem every_test (C : PinnedAction D) (hf : BundleFinite k I J Λ)
    (rels : ∀ K, OperatorRelations (S K) B.sub ι)
    (realize : SpectralRealization (ι := ι) I J Λ hr hc hu hz S)
    (h0 : GenericUnitaryCusp G k π)
    (hπ : SmoothAdmissibleUnitary (twistAction π η)) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)
    (compat : BundleCompatible k I J Λ S) (hecke : BundleHecke k I J Λ S)
    (K : BundleLevel G.group.adelic) (x : fixedSpace (twistAction π η) K.group)
    (hx : x ≠ 0) : EveryLabelTest I J Λ d hr hc hu hz S ι C K x := by
  intro w
  refine ⟨GeometricFrobeniusLift F k w,CuspidalLocalFactor k F n G V π h0 w,fun u => ?_⟩
  have ht := TameKummerTower F k w u ℓ hℓ
  refine ⟨ht,?_⟩
  intro W _ _ τ hτ T legs o Q laws gr op pure
  have eq := vector_all_labels T I J Λ d hr hc hu hz S hτ hf rels realize hπ hne compat hecke
    laws gr op pure K x hx
  exact ⟨fun h s hs t => (eq t).mp h s hs,
    fun h => (eq ht.some).mpr (fun s hs => h s hs ht.some)⟩
