import Escape119
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
open Field GroupModel InnerForms
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
variable {G : QuasiSplitModel F n} {a : InnerCocycle G.group} (P : InnerPresentation a)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (K : BundleLevel G.group.adelic)

def GlobalPointEscape : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (G : QuasiSplitModel F n)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
    (a : InnerCocycle G.group) (P : InnerPresentation a) (K : BundleLevel G.group.adelic),
    PointEscape k P Λ K

theorem reduction_goal (hs : GlobalPointEscape) : AdelicReductionGoal := by
  intro F _ n G k _ _ _ _ Λ _ a P K
  obtain ⟨C,hc,he⟩ := finite_representatives (G := G) P k K Λ (hs F n G k Λ a P K)
  exact ⟨C,hc.isCompact,he⟩

theorem finite_of_point_escape (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
    (I : PureInnerIndex G.group) (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
    (hs : GlobalPointEscape) : BundleFinite (G := G) k I J Λ :=
  finite_from_goal (G := G) k Λ I J (reduction_goal hs)

#print axioms reduction_goal
#print axioms finite_of_point_escape
