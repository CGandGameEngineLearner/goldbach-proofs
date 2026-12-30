import SelectionRead133
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

def SquareCenterSupply : Prop :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X), SquareIntegrableModCenter τ →
    ∃ Z : LocalWD p.frame K.frame, SquareCompletion K τ (T R K) Z

def CenterFamily : Prop := ReadsFS fs T ∧ FSWeilConditions fs

theorem family_from_completion (hs : SquareCenterSupply T) :
    ∃ f, CenterFamily f T := by
  let Z := fun (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (h : SquareIntegrableModCenter τ) =>
    (hs R K X τ h).choose
  refine ⟨fun R K X _ _ τ h => (Z R K X τ h).r,?_,?_⟩
  · intro R K X _ _ τ h b x
    obtain ⟨_,_,hr⟩ := (hs R K X τ h).choose_spec
    exact hr b x
  · apply (weil_realized_iff _).mp
    intro R K X _ _ τ h
    exact ⟨Z R K X τ h,rfl⟩

theorem center_family_unique (g : LeviFSAt C p) (geom : LeviSeparation C p)
    (hf : CenterFamily fs T) (hg : CenterFamily g T) :
    FSConjugate fs g :=
  fs_unique_from_center fs T g geom hf.1 hg.1 hf.2 hg.2

#print axioms family_from_completion
#print axioms center_family_unique
