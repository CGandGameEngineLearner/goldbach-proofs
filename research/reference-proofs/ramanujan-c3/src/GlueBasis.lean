import OrbitUnique
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]


open scoped Classical
attribute [local instance] SmoothModule.add SmoothModule.linear



variable (v : Ramanujan.Place F) (K : BundleLevel G.group.adelic) (i : I.I)


theorem glue_basis (a : G.group.localPoints v) (c : ℂ) :
    localGlue I J Λ v K i (Finsupp.single (↑a : G.group.localPoints v ⧸ localLevel G v K) c) =
      c • (ambientBundle I J Λ).π (atPlace G.group.level v a) (oneCell I J Λ K i 1) :=
  orbit_single _ _ _ (glue_fixed I J Λ v K i) a c

theorem glue_unique (f : (cosetModule (localLevel G v K) (localLevel_open v K)).V →ₗ[ℂ]
    (ambientAt I J Λ v).V)
    (he : ∀ a z, f ((cosetModule (localLevel G v K) (localLevel_open v K)).π a z) =
       (ambientAt I J Λ v).π a (f z))
    (h1 : f (Finsupp.single (↑(1 : G.group.localPoints v) :
      G.group.localPoints v ⧸ localLevel G v K) (1 : ℂ)) = oneCell I J Λ K i 1) :
    f = localGlue I J Λ v K i :=
  orbit_unique _ _ _ (glue_fixed I J Λ v K i) f he h1
