import FSEquiv130
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (f g : LeviFSAt C p)
def FSConjugate : Prop :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (h : SquareIntegrableModCenter τ),
    ∃ u : K.frame.G, u.val ∈ K.frame.J ∧ ∀ w, u * f R K X τ h w * u⁻¹ = g R K X τ h w

theorem FSConjugate.symm (e : FSConjugate f g) : FSConjugate g f := by
  intro R K X _ _ τ h
  obtain ⟨u,hu,he⟩ := e R K X τ h
  refine ⟨u⁻¹,K.frame.J.inv_mem hu,fun w => ?_⟩
  rw [← he]
  group

theorem change_square (e : FSConjugate f g)
    {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (P : LocalWD p.frame K.frame)
    (hp : FSSquare g K τ P) : FSSquare f K τ P := by
  obtain ⟨h,ht,u,hu,hw⟩ := hp
  obtain ⟨b,hb,he⟩ := e R K X τ h
  refine ⟨h,ht,u*b,K.frame.J.mul_mem hu hb,fun w => ?_⟩
  rw [← hw,← he]
  group

#print axioms change_square
