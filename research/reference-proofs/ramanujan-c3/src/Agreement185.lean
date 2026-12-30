import Fixed185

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
  (K₀ : BundleLevel G.group.adelic)
  (A : ExcursionWord (absoluteGaloisGroup F) B.G B.J →
      End ℂ (cuspUnion k I J P.Λ K₀))
  (ext : CuspExtension k I J P.Λ K₀ (L.operators P.Λ) A)
include ext

theorem occurs_iff (s : GlobalLabel F ℓ ι B) :
    L.occurs P s ↔ AllCopyLabel I J P.Λ P.hz K₀ A s := by
  unfold occurs AllCopyLabel
  apply exists_congr
  intro e
  apply and_congr_right
  intro _
  apply exists_congr
  intro hr
  apply exists_congr
  intro hc
  apply exists_congr
  intro hu
  exact (cusp_occurs_iff I J P.Λ (cuspIn k I J P.Λ K₀) A hr hc hu P.hz s
    (L.operators P.Λ) (fun _ _ _ => rfl) ext).symm

theorem comparison_iff :
    L.comparison P ↔ FullComparison I J P.Λ P.d P.hz K₀ A ι
      L.place L.centers (fun _ => L.order) := by
  have eq : L.occurs P = AllCopyLabel I J P.Λ P.hz K₀ A :=
    funext fun s => propext (L.occurs_iff P K₀ A ext s)
  unfold comparison formulaC2
  rw [eq]
  rfl


omit ext in
theorem uniqueExtension :
    ∃! A, CuspExtension k I J P.Λ K₀ (L.operators P.Λ) A :=
  cusp_glue k I J P.Λ K₀ _ (ambient_compatible I J P.Λ _ (L.bundle P.Λ)
    (level_action I J P.Λ (L.bundle P.Λ) (L.stable P.Λ) (L.equivariant P.Λ)))

omit ext in
theorem intrinsic_iff :
    L.comparison P ↔
    ∃! A, CuspExtension k I J P.Λ K₀ (L.operators P.Λ) A ∧
      FullComparison I J P.Λ P.d P.hz K₀ A ι L.place L.centers (fun _ => L.order) := by
  obtain ⟨T,ht,hu⟩ := L.uniqueExtension P K₀
  constructor
  · intro h
    exact ⟨T,⟨ht,(L.comparison_iff P K₀ T ht).mp h⟩,fun _ hg => hu _ hg.1⟩
  · rintro ⟨U,⟨he,h⟩,_⟩
    exact (L.comparison_iff P K₀ U he).mpr h

omit ext in
theorem all_labels (h : L.comparison P) (s : GlobalLabel F ℓ ι B) (hs : L.occurs P s)
    (v : Ramanujan.Place F) (t : TameSystem (L.place v) ℓ) :
    ∃ X, WDRestriction s (L.place v) t X ∧
      ∀ Q, L.localGraph π v Q → ∃ g : B.G, g.val ∈ B.J ∧
        (∀ a : (L.place v).weil, g.val * (X.r a).val * g.val⁻¹ =
          (P.d.element ^ (placeDegree k v : ℤ)) ^ ((L.place v).frame.degree a).toAdd *
            (Q.r a).val) ∧ Integration.conjMap g.val X.N = Q.N :=
  (h.2.2.2.2 s hs v t).exists

end FixedLegs
end
end ResearchSupport.Defs.Ramanujan.C3
#print axioms ResearchSupport.Defs.Ramanujan.C3.FixedLegs.comparison_iff
#print axioms ResearchSupport.Defs.Ramanujan.C3.FixedLegs.intrinsic_iff
#print axioms ResearchSupport.Defs.Ramanujan.C3.FixedLegs.all_labels
