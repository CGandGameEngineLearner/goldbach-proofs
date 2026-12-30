import Reduction118
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel MeasureTheory
noncomputable section
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    {a : InnerCocycle G.group} (P : InnerPresentation a)
    (K : BundleLevel G.group.adelic)

variable (Λ : CenterLattice G.group k)
def ReducedOutsideCompact : Prop :=
  ∃ C : Set G.group.adelic, IsCompact C ∧ ∀ g : G.group.adelic,
    (∃ x ∈ P.rational k, ∃ z ∈ Λ.subgroup, ∃ c ∈ C, ∃ u ∈ K.group,
      g = x * z * c * u) ∨ ContractedRadical (G := G) k P K g

theorem contracted_support (h : ReducedOutsideCompact (G := G) k P K Λ) :
    ∃ C : Set G.group.adelic, IsCompact C ∧
      ∀ f : G.group.adelic → ℂ,
        PeriodicLevel (P.rational k) Λ.subgroup K.group f →
        InnerCuspidal k P f → ∀ g, f g ≠ 0 →
        ∃ x ∈ P.rational k, ∃ z ∈ Λ.subgroup, ∃ c ∈ C, ∃ u ∈ K.group,
          g = x * z * c * u := by
  obtain ⟨C,hc,hr⟩ := h
  refine ⟨C,hc,?_⟩
  intro f hf hp g hg
  exact (hr g).resolve_right fun he => hg (vanish_of_contracted (G := G) k P K Λ f hf hp g he)

variable (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))

def BundleReduction : Prop :=
  ∀ K, ReducedOutsideCompact (G := G) k (InnerPresentation.identity G.group) K Λ ∧
    ∀ i (h : i ≠ I.neutral), ReducedOutsideCompact (G := G) k (J i h) K Λ

theorem reduction_finite [IsTopologicalGroup G.group.adelic]
    (hr : BundleReduction (G := G) k Λ I J) :
    BundleFinite (G := G) k I J Λ := by
  apply (Conjectures.GeneralizedRamanujan.UniformCuspSupport F n G k I J Λ).mpr
  intro K
  exact ⟨contracted_support (G := G) k _ K Λ (hr K).1,
    fun i h => contracted_support (G := G) k _ K Λ ((hr K).2 i h)⟩

#print axioms reduction_finite
