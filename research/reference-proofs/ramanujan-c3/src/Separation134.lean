import LeviClosed134
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

open Reynolds
variable {C p} {S : StandardLevi (G.group.localPoints v) r}
    (K : DualLeviAt C p S)

def DualLeviRadicalGoal : Prop := (by
  classical
  exact ∀ (F : Type) [Field F] (n m r : ℕ) (v : ResearchSupport.Defs.Ramanujan.Place F)
 (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (D : ResearchSupport.Defs.Ramanujan.C3.BasedDual G B r)
 (C : ResearchSupport.Defs.Ramanujan.C3.PinnedAction D) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v)
 (S : ResearchSupport.Defs.Ramanujan.C3.StandardLevi (G.group.localPoints v) r) (K : ResearchSupport.Defs.Ramanujan.C3.DualLeviAt C p S)
 (U : Subgroup (ResearchSupport.Defs.Ramanujan.C3.GLPoints m ℂ)),
 ResearchSupport.Defs.Ramanujan.C3.ZClosed U → ResearchSupport.Defs.Ramanujan.C3.ZIrreducible U →
 ResearchSupport.Defs.Ramanujan.C3.NormalIn U (K.frame.J.comap (ResearchSupport.Defs.Ramanujan.C3.asGL m).toMonoidHom) →
 ResearchSupport.Defs.Ramanujan.C3.AllUnipotent U → U = ⊥)

theorem separation_from_radical (h : DualLeviRadicalGoal) (C : PinnedAction D)
    (p : PlaceLift v) : LeviSeparation C p := by
  intro R L
  have hr : LeviRadicalFree L := h F n m r v G B D C p R L
  exact ⟨levi_domain L,levi_split L hr _⟩

#print axioms separation_from_radical
