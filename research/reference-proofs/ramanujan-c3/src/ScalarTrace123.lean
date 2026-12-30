import CellMatrix123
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

def ScalarAt (Z : PlaceKernel Y) (U : BundleLevel G.group.adelic) (i : I.I) (s : ℕ) : Prop :=
  ∀ (E : Coefficient B.G B.J s) (b : Fin s → Y.place.weil) (j : I.I) (g : G.group.adelic),
    let o := unitCoset (localLevel G v U) (localLevel_open v U)
    let x : G.group.localPoints v ⧸ localLevel G v U →₀ ℂ :=
      (Z.value s E b).op (cosetModule (localLevel G v U) (localLevel_open v U)) o
    glueWeight I J Λ U i *
      ambientValue I J Λ j g (threeSteps (R s) (Y.place.toGlobal ∘ b) E (oneCell I J Λ U i 1)) =
        x.sum (fun q c => c * fiberEntry I J Λ v U i j g q)

theorem scalar_at_iff (Z : PlaceKernel Y) (U : BundleLevel G.group.adelic) (i : I.I) (s : ℕ) :
    ScalarAt I J Λ Y R Z U i s ↔ UnitTraceAt I J Λ Y R Z U i s := by
  constructor
  · intro h E b
    apply trace_ext
    intro j g
    exact (cell_matrix I J Λ v U i (threeSteps (R s) (Y.place.toGlobal ∘ b) E) j g).trans ((h E b j g).trans (trace_sum I J Λ v U i j g _).symm)
  intro h E b j g
  exact (cell_matrix I J Λ v U i (threeSteps (R s) (Y.place.toGlobal ∘ b) E) j g).symm.trans ((congrArg (ambientValue I J Λ j g) (h E b)).trans
    (trace_sum I J Λ v U i j g _))

#print axioms scalar_at_iff
