import LevelUnique122
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison GRPoint GRTrace
noncomputable section
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  (R : AmbientLegs I J Λ B)

theorem all_levels_iff :
    (∃ L, AmbientAction I J Λ L R ∧ ∀ K, TraceLegUnramified B (L K)) ↔
    PreservesLevels I J Λ R ∧ AmbientEquivariance I J Λ R ∧ TraceOnGenerators I J Λ R := by
  constructor
  · rintro ⟨L,act,hi⟩
    exact ⟨fun K i => (level_stable_iff _ (R i) (ambient_injective I J Λ K)).mpr
      ⟨L K i,act.1 K i⟩,act.2,generators_from_levels I J Λ R L act hi⟩
  rintro ⟨stable,eqv,hi⟩
  exact ⟨_,level_action I J Λ R stable eqv,(trace_generators_iff I J Λ R stable).mp hi⟩

#print axioms all_levels_iff
