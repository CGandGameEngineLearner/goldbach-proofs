import InducedLegs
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


def placeLevels (D : BasedDual G B r) (p : PlaceLift v) (K : BundleLevel G.group.adelic) (j : ℕ) :=
  inducedLegs B p j D (L K j)

def placeAmbient (D : BasedDual G B r) (p : PlaceLift v) : AmbientLegs I J Λ B :=
  fun j => inducedLegs B p j D (R j)

theorem place_action (D : BasedDual G B r) (p : PlaceLift v)
    (act : AmbientAction I J Λ L R) :
    AmbientAction I J Λ (placeLevels I J Λ L D p) (placeAmbient I J Λ R D p) :=
  ⟨fun K j => induced_comparison B p j D (act.1 K j),
    fun a j => induced_comparison B p j D (act.2 a j)⟩
