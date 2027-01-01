import FactorCenter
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

def HasBundleWindow : Prop :=
  ∃ (M : SmoothModule (G.group.localPoints v)) (Z : PlaceLegs Y)
    (R : ∀ i, LegMaps M.V (absoluteGaloisGroup F) B.G B.J i)
    (j : ∀ K : BundleLevel G.group.adelic, CuspidalBundle k I J Λ K.group →ₗ[ℂ] M.V)
    (f : V →ₗ[ℂ] M.V),
    TwistCenterLaw d Y Z ∧
    Submodule.span ℂ (WindowImages Y.place M Z R (2 * finrank ℂ (End ℂ (Fin m → ℂ)))) = ⊤ ∧
    (∀ K, Function.Injective (j K)) ∧
    (∀ K i, LegComparison (MonoidHom.id _) (j K) (L K i) (R i)) ∧
    (∀ g x, f (twistAction π η (atPlace G.group.level v g) x) = M.π g (f x)) ∧
    ∀ K (x : fixedSpace (twistAction π η) K.group),
      j K (embedCusp k I J Λ K.group hr hc hu hz K.op x) = f x.val

variable (c : HasBundleWindow d I J Λ hr hc hu hz L Y)
include c in
theorem level_word (hi : SmoothIrreducible π) (K : BundleLevel G.group.adelic)
    (b : ExcursionWord Y.place.weil B.G B.J) (hb : b.arity = 2 * finrank ℂ (End ℂ (Fin m → ℂ)))
    (x : fixedSpace (twistAction π η) K.group) :
    wordOperator (L K) (globalizeWord (B := B) Y.place b) (embedCusp k I J Λ K.group hr hc hu hz K.op x) =
      localScalar Y.center Y.localFactor.1 d b • embedCusp k I J Λ K.group hr hc hu hz K.op x := by
  obtain ⟨M,Z,R,j,f,shift,cover,faithful,refinement,translate,neutral⟩ := c
  let y := embedCusp k I J Λ K.group hr hc hu hz K.op x
  let a := globalizeWord (B := B) Y.place b
  have eq : wordOperator R a (j K y) =
      j K (wordOperator (L K) a y) :=
    transport_three_steps (refinement K a.arity) (canonical a) a.legs y
  apply faithful K
  change j K (wordOperator (L K) a y) = j K (_ • y)
  have ey : j K y = f x.val := neutral K x
  rw [← eq,map_smul,ey]
  apply (on_window_span Y.place M Z R b (f x.val) ?_).trans
  · exact factor_center d Y hi _ shift M f translate b x.val
  · rw [hb,cover];trivial
