import Bound118
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel MeasureTheory
noncomputable section
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    {a : InnerCocycle G.group} (P : InnerPresentation a)
    (K : BundleLevel G.group.adelic)

variable (Λ : CenterLattice G.group k)

theorem reduction_mono {L : BundleLevel G.group.adelic} (hle : L.group ≤ K.group)
    (h : ReducedOutsideCompact (G := G) k P L Λ) :
    ReducedOutsideCompact (G := G) k P K Λ := by
  obtain ⟨C,hc,hr⟩ := h
  refine ⟨C,hc,fun g => ?_⟩
  rcases hr g with ⟨x,hx,z,hz,c,hm,u,hu,e⟩|⟨R,hr,hb,ha⟩
  · exact Or.inl ⟨x,hx,z,hz,c,hm,u,hle hu,e⟩
  · refine Or.inr ⟨R,hr,hb,?_⟩
    intro U j hj y
    obtain ⟨x,hx,t,ht,eq⟩ := ha U j hj y
    exact ⟨x,hx,t,hle ht,eq⟩

theorem cofinal_reduction
    (I : PureInnerIndex G.group)
    (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
    (h : ∀ K : BundleLevel G.group.adelic,
      ∀ (a : InnerCocycle G.group) (P : InnerPresentation a),
      ∃ L : BundleLevel G.group.adelic, L.group ≤ K.group ∧
        ReducedOutsideCompact (G := G) k P L Λ) :
    BundleReduction (G := G) k Λ I J := by
  have aux (K : BundleLevel G.group.adelic) {a : InnerCocycle G.group}
      (P : InnerPresentation a) : ReducedOutsideCompact (G := G) k P K Λ := by
    obtain ⟨L,hl,hr⟩ := h K a P
    exact reduction_mono (G := G) k P K Λ hl hr
  exact fun K => ⟨aux K _, fun _ _ => aux K _⟩

#print axioms cofinal_reduction
