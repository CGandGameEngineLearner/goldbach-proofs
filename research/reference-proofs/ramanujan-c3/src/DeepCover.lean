import BundleTrace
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


def DeepCover : Prop :=
  ∃ Z : PlaceLegs Y, TwistCenterLaw d Y Z ∧
    ∀ (K : BundleLevel G.group.adelic) i, ∃ U : BundleLevel G.group.adelic, U.group ≤ K.group ∧
      oneCell I J Λ U i 1 ∈ Submodule.span ℂ
      (WindowImages Y.place (ambientAt I J Λ v) Z R (2 * finrank ℂ (End ℂ (Fin m → ℂ))))



theorem span_trace {U : Type} [AddCommGroup U] [Module ℂ U] {A : Type} [Group A]
    (S : Set U) (T : A →* End ℂ U) (h : ∀ a x, x ∈ S → T a x ∈ S)
    (x y : U) (hx : x ∈ Submodule.span ℂ S)
    {d : ℕ} (t : Fin d → A) {n : ℕ} (hn : 0 < n)
    (e : ∑ i, T (t i) x = (n : ℂ) • y) : y ∈ Submodule.span ℂ S := by
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : (n : ℂ) • y ∈ Submodule.span ℂ S := by
    rw [← e]
    exact Submodule.sum_mem _ fun i _ => span_preserved S _ (h (t i)) hx
  simpa [smul_smul,h0] using (Submodule.span ℂ S).smul_mem (n : ℂ)⁻¹ hs

theorem deep_cover_iff (act : AmbientAction I J Λ L R) :
    DeepCover d I J Λ Y R ↔ UnitCover d I J Λ Y R := by
  constructor
  · rintro ⟨Z,hz,h⟩
    refine ⟨Z,hz,fun K i => ?_⟩
    obtain ⟨U,hu,hs⟩ := h K i
    obtain ⟨r,t,n,hn,_,e⟩ := bundle_trace I J Λ K U i hu
    exact span_trace _ (ambientBundle I J Λ).π (move_window I J Λ L Y R act Z _)
      _ _ hs t hn e
  · rintro ⟨Z,hz,h⟩
    exact ⟨Z,hz,fun K i => ⟨K,le_rfl,h K i⟩⟩
