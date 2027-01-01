import PlaceAction
open GRPoint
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
  (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

theorem check_induced
    (rels : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K))
    (hi : SmoothIrreducible π) (hf : BundleFinite k I J Λ)
    (h : ∀ w, HasBundleWindow d I J Λ hr hc hu hz (placeLevels I J Λ L D (Y w).place) (Y w))
    (K : BundleLevel G.group.adelic) (l : List (PlaceWord Y)) (x : fixedSpace (twistAction π η) K.group) :
    CheckWords I J Λ d hr hc hu hz (fun K => wordOperator (L K)) Y K l x := by
  intro i _
  have := hf K
  let T := errorAt I J Λ d (fun K => wordOperator (L K)) Y K i
  let y := embedCusp k I J Λ K.group hr hc hu hz K.op x
  have he : T y = 0 := by
    apply sub_eq_zero.mpr
    have e := level_word d I J Λ hr hc hu hz (placeLevels I J Λ L D (Y i.1).place)
      (Y i.1) (h i.1) hi K i.2.val i.2.property x
    have eq : wordOperator (placeLevels I J Λ L D (Y i.1).place K)
        (globalizeWord (B := B) (Y i.1).place i.2.val) =
        wordOperator (L K) (globalizeWord (B := B) (Y i.1).place i.2.val) :=
      induced_word B (Y i.1).place D (L K) (rels K) (ha K) i.2.val
    exact (congrArg (fun op : End ℂ (CuspidalBundle k I J Λ K.group) => op y) eq.symm).trans e
  exact rank_power_kills T y he
