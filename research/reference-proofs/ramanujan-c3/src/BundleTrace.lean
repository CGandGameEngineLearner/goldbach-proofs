import ShiftSum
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


theorem bundle_trace (K U : BundleLevel G.group.adelic) (i : I.I) (h : U.group ≤ K.group) :
    ∃ (d : ℕ) (t : Fin d → G.group.adelic) (n : ℕ), 0 < n ∧ (∀ j, t j ∈ K.group) ∧
      (∑ j, (ambientBundle I J Λ).π (t j) (oneCell I J Λ U i 1)) =
        (n : ℂ) • oneCell I J Λ K i 1 := by
  obtain ⟨d,t,ht,he,hp⟩ := level_reps K U
  let Γ := innerRational (k := k) I J i
  refine ⟨d,t,fiberCount Γ Λ.subgroup U.group t,fiber_pos _ _ _ _ he,ht,?_⟩
  refine shift_sum _ (bundle_locally_fixed I J Λ) (oneCell I J Λ U i 1) (oneCell I J Λ K i 1) t _ ?_
  exact trace_single Γ Λ.subgroup K.group U.group t Λ.central h ht hp i
