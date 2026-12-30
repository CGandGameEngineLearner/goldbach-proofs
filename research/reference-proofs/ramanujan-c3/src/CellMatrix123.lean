import TraceSum123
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

theorem cell_matrix (T : End ℂ (ambientBundle I J Λ).V) (j : I.I) (g : G.group.adelic) :
    ambientValue I J Λ j g
      (T (traceGlue I J Λ v K i (unitCoset (localLevel G v K) (localLevel_open v K)))) =
    glueWeight I J Λ K i * ambientValue I J Λ j g (T (oneCell I J Λ K i 1)) := by
  let w := glueWeight I J Λ K i
  let l := ambientValue I J Λ j g
  have e := congrArg (fun x : (ambientBundle I J Λ).V => l (T (w • x))) (glue_unit I J Λ v K i)
  refine e.trans ?_
  exact (congrArg l (map_smul T w (oneCell I J Λ K i 1))).trans (map_smul l w _)

#print axioms cell_matrix
