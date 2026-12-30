import CuspConsequence131
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

def LeviSeparation (C : PinnedAction D) (p : PlaceLift v) : Prop :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R),
    IsDomain (regularTuples K.frame.J 1) ∧
    SplitFiniteTranslations K.frame.G K.frame.J (2 * finrank ℂ (End ℂ (Fin m → ℂ)))

def WeilRealized : Prop :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (h : SquareIntegrableModCenter τ),
    ∃ Z : LocalWD p.frame K.frame, Z.r = fs R K X τ h

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (P : LocalWD p.frame K.frame)


theorem levi_weil_compare (geom : LeviSeparation C p) (Q : LocalWD p.frame K.frame)
    (he : ∀ b : ExcursionWord p.weil K.frame.G K.frame.J,
      b.arity = 2 * finrank ℂ (End ℂ (Fin m → ℂ)) → jointValue P.r b = jointValue Q.r b) :
    ∃ g : K.frame.G, g.val ∈ K.frame.J ∧ ∀ w, g * P.r w * g⁻¹ = Q.r w := by
  let := (geom R K).1
  exact fixed_arity_conjugacy P.r Q.r K.frame.sub (frame_points K.frame _) (geom R K).2
    (P.spanning_of_weil_orbit (WeilRigidity.closed_weil_orbit P))
    (Q.spanning_of_weil_orbit (WeilRigidity.closed_weil_orbit Q)) he

theorem square_iff_fs (geom : LeviSeparation C p) (hr : ReadsFS fs T)
    (hw : WeilRealized fs) :
    SquareCompletion K τ (T R K) P ↔ FSSquare fs K τ P := by
  refine ⟨?_,FSSquare.read fs T K τ P hr⟩
  rintro ⟨h,hu,ht⟩
  have : Nontrivial X := h.1.1.1
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  obtain ⟨Z,hZ⟩ := hw R K X τ h
  refine ⟨h,hu,?_⟩
  rw [← hZ]
  apply levi_weil_compare K Z geom P
  intro b _
  rw [hZ]
  apply smul_left_injective ℂ hx
  exact (hr R K X τ h b x).symm.trans (ht b x)

#print axioms square_iff_fs
