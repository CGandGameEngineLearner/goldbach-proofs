import NeutralCopy
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
open scoped Classical
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* End ℂ V}
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k (twistAction π η) e) (hc : CompactModuloCenter G k (twistAction π η) e)
  (hu : Cuspidal G k (twistAction π η) e) (hz : Λ.subgroup ≤ (twistAction π η).ker)
  (L : ∀ K : BundleLevel G.group.adelic, ∀ i,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J i)
  (Y : LocalChoice C π v)
  (R : AmbientLegs I J Λ B)

def ambientAt (w : Ramanujan.Place F) : SmoothModule (G.group.localPoints w) where
  V := (ambientBundle I J Λ).V
  π := (ambientBundle I J Λ).π.comp (atPlace G.group.level w)
  smooth x := IsOpen.preimage (LocalExtraction.continuous_atPlace G.group.level w)
    ((ambientBundle I J Λ).smooth x)

def WindowCover : Prop :=
  ∃ Z : PlaceLegs Y, TwistCenterLaw d Y Z ∧
    Submodule.span ℂ (WindowImages Y.place (ambientAt I J Λ v) Z R
      (2 * finrank ℂ (End ℂ (Fin m → ℂ)))) = ⊤

theorem window_from_cover (ha : AmbientAction I J Λ L R) (hw : WindowCover d I J Λ Y R)
    (hi : SmoothIrreducible (twistAction π η)) (K : BundleLevel G.group.adelic)
    (x : fixedSpace (twistAction π η) K.group) (hx : x ≠ 0) :
    HasBundleWindow d I J Λ hr hc hu hz L Y := by
  obtain ⟨Z,hs,hc'⟩ := hw
  obtain ⟨f,hf,hj⟩ := neutral_copy I J Λ hr hc hu hz hi K x hx
  exact ⟨ambientAt I J Λ v,Z,R,intoAmbient I J Λ,f,hs,hc',ambient_injective I J Λ,
    ha.1,fun g => hf (atPlace G.group.level v g),hj⟩
