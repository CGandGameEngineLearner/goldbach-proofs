import OneCellMove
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


def UnitCover : Prop :=
  ∃ Z : PlaceLegs Y, TwistCenterLaw d Y Z ∧
    ∀ K i, oneCell I J Λ K i 1 ∈ Submodule.span ℂ
      (WindowImages Y.place (ambientAt I J Λ v) Z R (2 * finrank ℂ (End ℂ (Fin m → ℂ))))


theorem span_preserved {U : Type} [AddCommGroup U] [Module ℂ U] (S : Set U) (f : End ℂ U)
    (h : ∀ x ∈ S, f x ∈ S) : Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap f :=
  Submodule.span_le.mpr fun x hx => Submodule.subset_span (h x hx)

theorem unit_cover_iff (act : AmbientAction I J Λ L R) :
    UnitCover d I J Λ Y R ↔ CellCover d I J Λ Y R := by
  constructor
  · rintro ⟨Z,hz,h⟩
    refine ⟨Z,hz,fun K i t => ?_⟩
    have e := span_preserved _ ((ambientBundle I J Λ).π t⁻¹)
      (move_window I J Λ L Y R act Z _ t⁻¹) (h (moveLevel K t) i)
    rw [Submodule.mem_comap,oneCell_move] at e
    exact e
  · rintro ⟨Z,hz,h⟩
    exact ⟨Z,hz,fun K i => h K i 1⟩
