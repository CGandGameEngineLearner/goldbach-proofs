import ShrinkFree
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



omit [IsTopologicalGroup G.group.adelic] in
theorem rational_discrete {a : InnerCocycle G.group} (P : InnerPresentation a) :
    DiscreteTopology (P.rational k) := by
  have hd : IsDiscrete ((P.model.diagonal k).range : Set P.model.adelic) :=
    isDiscrete_iff_discreteTopology.mpr (GRPeriods.diagonal_discrete P.model k)
  exact isDiscrete_iff_discreteTopology.mp (hd.image P.transfer.toHomeomorph.isInducing)

omit [IsTopologicalGroup G.group.adelic] in
theorem inner_discrete (i : I.I) :
    DiscreteTopology (innerRational (k := k) I J i) := by
  classical
  let D : Subgroup G.group.adelic → Prop := fun H => DiscreteTopology H
  change D (innerRational (k := k) I J i)
  unfold innerRational
  split
  · exact rational_discrete (G := G) _
  · exact rational_discrete (G := G) _

theorem inner_shrink (K : BundleLevel G.group.adelic) (i : I.I) :
    ∃ U : BundleLevel G.group.adelic, U.group ≤ K.group ∧
      ∀ g ∈ innerRational (k := k) I J i, g ∈ U.group → g = 1 := by
  let := adelic_disconnected G.group
  exact shrink_free K _ (inner_discrete I J i)
