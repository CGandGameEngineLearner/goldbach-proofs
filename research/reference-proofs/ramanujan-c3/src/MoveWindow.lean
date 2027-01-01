import PostWindow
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



theorem act_product {A U : Type} [Group A] [AddCommGroup U] [Module ℂ U]
    (T : A →* End ℂ U) (b g : A) (x : U) : T b (T g x) = T (b*g) x := by
  rw [map_mul,mul_apply_eq_comp]

theorem move_window (act : AmbientAction I J Λ L R) (Z : PlaceLegs Y) (s : ℕ)
    (a : G.group.adelic) (x : (ambientBundle I J Λ).V)
    (h : x ∈ WindowImages Y.place (ambientAt I J Λ v) Z R s) :
    (ambientBundle I J Λ).π a x ∈ WindowImages Y.place (ambientAt I J Λ v) Z R s := by
  obtain ⟨M,f,hf,hw,y,rfl⟩ := h
  obtain ⟨b,hb,he⟩ := splitAway G.group.level v a
  let T := (ambientBundle I J Λ).π
  refine ⟨M,(T b).comp f,?_,post_window _ _ _ _ _ hw _ (act.2 b s),M.π (a v) y,?_⟩
  · intro g z
    exact (congrArg (T b) (hf g z)).trans ((act_product T b _ _).trans
      ((congrArg (fun c => T c (f z)) (he g)).trans (act_product T _ b _).symm))
  · exact (congrArg (T b) (hf (a v) y)).trans ((act_product T b _ _).trans
      (congrArg (fun c => T c (f y)) hb.symm))
