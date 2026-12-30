import Agreement185


namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {I : PureInnerIndex G.group}
  {J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i)}
  [IsTopologicalGroup G.group.adelic]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}


namespace FixedLegs
variable (L : FixedLegs C I J ι k) (P : DegreeSetup k D π)

theorem localGraph_iff (v : Ramanujan.Place F)
    (Q : LocalWD (L.place v).frame (localDual B (L.place v))) :
    L.localGraph π v Q ↔
      ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
        (τ : G.group.localPoints v →* End ℂ W),
        LocalFactor G π v τ ∧ LocalInductionGraph (L.levi v) L.order τ Q := by
  rfl

/-- At a witnessing level the projection is computed on the full sum,
not on an endomorphism algebra compressed to the neutral component. -/
theorem projection_iff (s : GlobalLabel F ℓ ι B) :
    L.occurs P s ↔
    ∃ e : V →ₗ[ℂ] ℂ, e ≠ 0 ∧
    ∃ (hr : RationalEval k (twistAction π P.η) e)
      (hc : CompactModuloCenter G k (twistAction π P.η) e)
      (hu : Cuspidal G k (twistAction π P.η) e)
      (K : BundleLevel G.group.adelic),
      let T := L.operators P.Λ K
      let j := embedCusp k I J P.Λ K.group hr hc hu P.hz K.op
      FiniteDimensional ℂ (CuspidalBundle k I J P.Λ K.group) ∧
      SpannedByJoint T ∧ Function.Injective j ∧
        ∃ E, JointProjection T (jointValue s.σ) E ∧ ∃ x, E (j x) ≠ 0 := by
  constructor
  · rintro ⟨e,he,hr,hc,hu,K,_,hf,h⟩
    exact ⟨e,he,hr,hc,hu,K,hf,h⟩
  · rintro ⟨e,he,hr,hc,hu,K,hf,h⟩
    exact ⟨e,he,hr,hc,hu,K,K.compact,hf,h⟩

theorem tempered_of_relative (h : L.relativeTheoremC) (hℓ : ringChar F ≠ ℓ)
    (hπ : GenericUnitaryCusp G k π) : EveryLocalTempered G π := by
  obtain ⟨⟨N⟩,hc⟩ := h hℓ V π hπ
  exact (hc N).1

end FixedLegs
end
end ResearchSupport.Defs.Ramanujan.C3
#print axioms ResearchSupport.Defs.Ramanujan.C3.FixedLegs.localGraph_iff
#print axioms ResearchSupport.Defs.Ramanujan.C3.FixedLegs.projection_iff
#print axioms ResearchSupport.Defs.Ramanujan.C3.FixedLegs.tempered_of_relative
