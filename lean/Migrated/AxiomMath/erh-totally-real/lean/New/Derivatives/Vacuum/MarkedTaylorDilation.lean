import New.Derivatives.Vacuum.TaylorPoint

/-! # Scalar dilation of the Taylor point of an additive exponential -/

noncomputable section
open CategoryTheory AlgebraicGeometry MvPowerSeries CommRingCat New

namespace New.MarkedFrame

variable {Λ : Type} [Fintype Λ] {S : Scheme}
    {e : (Λ → ℂ) → (Spec (of ℂ) ⟶ S)}
    {x : Spec (of (MvPowerSeries Λ ℂ)) ⟶ S}

/-- The Taylor point commutes with a diagonal linear change of source coordinates. -/
theorem IsTaylorPoint.rescale (hx : IsTaylorPoint e x) (c : Λ → ℂ) :
    IsTaylorPoint (fun v ↦ e (c * v)) (specMap (MvPowerSeries.rescale c) ≫ x) := by
  intro U land
  have land' : LandsIn (e 0) U := by simpa using land
  refine ⟨(hx land').1.comp _, fun g hg v ↦ ?_⟩
  rw [hg (ofHom (MvPowerSeries.rescale c)) x (hx land').1]
  have line (F : MvPowerSeries Λ ℂ) :
      alongLine v (MvPowerSeries.rescale c F) = alongLine (c * v) F := by
    simp [alongLine,rescale_rescale]
  exact (line _).trans (((hx land').2 g hg _).trans (congrArg taylorAtZero (funext fun t ↦
    congrArg (g _) (congrArg e (funext fun i ↦ by simp [mul_left_comm])))))

/-- Agreement of a scalar action with dilation on the analytic family holds on its Taylor point. -/
theorem IsTaylorPoint.dilation_eq (hx : IsTaylorPoint e x) (n : ℕ) (f : S ⟶ S)
    (action : ∀ v, e ((fun _ ↦ (n : ℂ)) * v) = e v ≫ f) :
    specMap (MvPowerSeries.rescale (fun _ : Λ ↦ (n : ℂ))) ≫ x = x ≫ f := by
  apply IsTaylorPoint.unique (hx.rescale _)
  simpa only [action] using hx.comp_hom f

end New.MarkedFrame
