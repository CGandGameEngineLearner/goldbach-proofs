import P2Consequence149
theorem Conjectures.GeneralizedRamanujan.LeviPureClosure :
  (by
  classical
  exact ∀ (F : Type) [Field F] (n m r : ℕ) (v : ResearchSupport.Defs.Ramanujan.Place F)
 (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (D : ResearchSupport.Defs.Ramanujan.C3.BasedDual G B r)
 (C : ResearchSupport.Defs.Ramanujan.C3.PinnedAction D) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v)
 (S : ResearchSupport.Defs.Ramanujan.C3.StandardLevi (G.group.localPoints v) r) (K : ResearchSupport.Defs.Ramanujan.C3.DualLeviAt C p S)
 (P : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame K.frame),
 (∀ s : Finset (ResearchSupport.Defs.Ramanujan.C3.ExcursionWord _ K.frame.G K.frame.J), ∀ ε : ℝ, 0 < ε →
   ∃ Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame K.frame, ResearchSupport.Defs.Ramanujan.C3.PureZero Q ∧
    ∀ i ∈ s, ‖ResearchSupport.Defs.Ramanujan.C3.jointValue Q.r i - ResearchSupport.Defs.Ramanujan.C3.jointValue P.r i‖ < ε) ↔
 ∃ Z : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame K.frame, Z.r = P.r ∧ ResearchSupport.Defs.Ramanujan.C3.PureZero Z) := by
  intro F _ n m r v G B D C p S K P
  rw [← ResearchSupport.Defs.Ramanujan.C3.levi_pure_iff K P]
  constructor
  · intro h s ε he
    obtain ⟨Q,hq,ha⟩ := h s ε he
    exact ⟨⟨Q,hq⟩,ha⟩
  · intro h s ε he
    obtain ⟨Q,ha⟩ := h s ε he
    exact ⟨Q.val,Q.property,ha⟩

#print axioms Conjectures.GeneralizedRamanujan.LeviPureClosure
#print axioms ResearchSupport.Defs.Ramanujan.C3.pure_closure_consequence
