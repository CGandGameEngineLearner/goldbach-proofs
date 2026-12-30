import UnitWindow123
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

abbrev PlaceKernel := CenterKernel (G.group.localPoints v) Y.place.weil B.G B.J

def DegreeReadout (Z : PlaceKernel Y) : Prop :=
  ∀ b : ExcursionWord Y.place.weil B.G B.J, ∀ y : Y.W,
    (Z.value b.arity (canonical b) b.legs).op (factorShift d Y) y =
      (Y.center (d.degreeWord Y.place (Reynolds.based_orbit D).generates b)).op
        (admissibleSpace Y.localFactor.1) y

def UnitTraceAt (Z : PlaceKernel Y) (U : BundleLevel G.group.adelic) (i : I.I) (s : ℕ) : Prop :=
  let o := unitCoset (localLevel G v U) (localLevel_open v U)
  let f := traceGlue I J Λ v U i
  ∀ C g, threeSteps (R s) (Y.place.toGlobal ∘ g) C (f o) =
    f ((Z.value s C g).op (cosetModule (localLevel G v U) (localLevel_open v U)) o)

def UnitTrace : Prop :=
  ∃ Z : PlaceKernel Y, DegreeReadout d Y Z ∧
    ∀ (K : BundleLevel G.group.adelic) i, ∃ U : BundleLevel G.group.adelic, U.group ≤ K.group ∧
      UnitTraceAt I J Λ Y R Z U i (2 * finrank ℂ (End ℂ (Fin m → ℂ)))

theorem unit_trace_at_iff (eqv : AmbientEquivariance I J Λ R)
    (Z : PlaceKernel Y) (U : BundleLevel G.group.adelic) (i : I.I) (s : ℕ) :
    WindowComparison Y.place.frame Y.place.toGlobal (traceGlue I J Λ v U i)
        (Z.smooth.legs (cosetModule (localLevel G v U) (localLevel_open v U)) s) (R s) ↔
    UnitTraceAt I J Λ Y R Z U i s :=
  unit_window_iff _ (localLevel_open v U) (ambientAt I J Λ v) _ (traceGlue_equivariant I J Λ v U i)
    Z Y.place.frame Y.place.toGlobal (R s) (fun a => eqv (atPlace G.group.level v a) s)

#print axioms unit_trace_at_iff
