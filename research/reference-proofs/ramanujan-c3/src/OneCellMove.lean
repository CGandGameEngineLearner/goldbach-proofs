import DeltaMove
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


theorem oneCell_move (K : BundleLevel G.group.adelic) (i : I.I) (t : G.group.adelic) :
    (ambientBundle I J Λ).π t⁻¹ (oneCell I J Λ (moveLevel K t) i 1) = oneCell I J Λ K i t := by
  apply Subtype.ext
  funext j g
  let δ (U : BundleLevel G.group.adelic) (x : G.group.adelic) :=
    deltaCell (innerRational (k := k) I J i) Λ.subgroup U.group x
  let f (U : BundleLevel G.group.adelic) (x : G.group.adelic) : I.I → G.group.adelic → ℂ :=
    Pi.single i (δ U x)
  change f (moveLevel K t) 1 j (g*t⁻¹) = f K t j g
  by_cases h : j = i
  · subst j
    simp only [f,Pi.single_eq_same]
    exact delta_move _ _ _ _ _
  · simp [f,Pi.single_eq_of_ne h]
