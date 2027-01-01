import LeviConsequence135
theorem Conjectures.GeneralizedRamanujan.DualLeviRadical : (by
  classical
  exact ∀ (F : Type) [Field F] (n m r : ℕ) (v : ResearchSupport.Defs.Ramanujan.Place F)
 (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (D : ResearchSupport.Defs.Ramanujan.C3.BasedDual G B r)
 (C : ResearchSupport.Defs.Ramanujan.C3.PinnedAction D) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v)
 (S : ResearchSupport.Defs.Ramanujan.C3.StandardLevi (G.group.localPoints v) r) (K : ResearchSupport.Defs.Ramanujan.C3.DualLeviAt C p S)
 (U : Subgroup (ResearchSupport.Defs.Ramanujan.C3.GLPoints m ℂ)),
 ResearchSupport.Defs.Ramanujan.C3.ZClosed U → ResearchSupport.Defs.Ramanujan.C3.ZIrreducible U →
 ResearchSupport.Defs.Ramanujan.C3.NormalIn U (K.frame.J.comap (ResearchSupport.Defs.Ramanujan.C3.asGL m).toMonoidHom) →
 ResearchSupport.Defs.Ramanujan.C3.AllUnipotent U → U = ⊥) :=
  ResearchSupport.Defs.Ramanujan.C3.Reynolds.dual_levi_radical

#print axioms Conjectures.GeneralizedRamanujan.DualLeviRadical
#print axioms ResearchSupport.Defs.Ramanujan.C3.levi_consequence
