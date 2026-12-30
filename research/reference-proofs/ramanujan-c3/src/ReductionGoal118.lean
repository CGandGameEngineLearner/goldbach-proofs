import ReducedAgreement118
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
def AdelicReductionGoal : Prop := (by
  classical
  exact ∀ (F : Type) [Field F] (n : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Λ : ResearchSupport.Defs.Ramanujan.C3.CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
    (a : ResearchSupport.Defs.Ramanujan.C3.InnerCocycle G.group) (P : ResearchSupport.Defs.Ramanujan.C3.InnerPresentation a) (K : ResearchSupport.Defs.Ramanujan.C3.BundleLevel G.group.adelic),
    ∃ C : Set G.group.adelic, IsCompact C ∧ ∀ g : G.group.adelic,
      (∃ x ∈ P.rational k, ∃ z ∈ Λ.subgroup, ∃ c ∈ C, ∃ u ∈ K.group,
        g = x * z * c * u) ∨
      ∃ R : ResearchSupport.Defs.Ramanujan.C3.GroupModel F n, R.geom < P.model.geom ∧
        (∃ B, ResearchSupport.Defs.Ramanujan.C3.IsBorelOf B P.model.geom ∧ B ≤ R.geom) ∧
        (∃ U : ResearchSupport.Defs.Ramanujan.C3.GroupModel F n, U.geom ≤ P.model.geom ∧ ResearchSupport.Defs.Ramanujan.C3.IsUnipotentRadicalOf U.geom R.geom) ∧
        ∀ (U : ResearchSupport.Defs.Ramanujan.C3.GroupModel F n) (h : U.geom ≤ P.model.geom),
          ResearchSupport.Defs.Ramanujan.C3.IsUnipotentRadicalOf U.geom R.geom →
          ∀ u : U.adelic, ∃ x ∈ P.rational k, ∃ t ∈ K.group,
            P.transfer (ResearchSupport.Defs.Ramanujan.C3.GroupModel.adelicMap h u) = x * g * t * g⁻¹)

variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
    (I : PureInnerIndex G.group) (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))

theorem reduction_from_goal (H : AdelicReductionGoal) :
    BundleReduction (G := G) k Λ I J := by
  have aux (K : BundleLevel G.group.adelic) {a : InnerCocycle G.group} (P : InnerPresentation a) :
      ReducedOutsideCompact (G := G) k P K Λ := by
    obtain ⟨C,hc,ha⟩ := H F n G k Λ a P K
    refine ⟨C,hc,fun g => ?_⟩
    rcases ha g with h|⟨R,hr,hb,_,hu⟩
    · exact Or.inl h
    · exact Or.inr ⟨R,hr,hb,hu⟩
  exact fun K => ⟨aux K _,fun i hi => aux K _⟩

theorem finite_from_goal (H : AdelicReductionGoal) :
    BundleFinite (G := G) k I J Λ :=
  reduction_finite (G := G) k Λ I J (reduction_from_goal (G := G) k Λ I J H)

#print axioms finite_from_goal
