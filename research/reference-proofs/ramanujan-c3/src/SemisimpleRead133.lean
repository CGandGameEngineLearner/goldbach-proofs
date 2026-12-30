import LeviRead133
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

def FSWeilConditions : Prop :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (h : SquareIntegrableModCenter τ),
    let u := fs R K X τ h
    (∀ w, K.frame.proj (u w) = K.frame.action w) ∧
    Finite (inertiaImage u p.frame.degree.ker) ∧
    IsOpen ((u.comp p.frame.degree.ker.subtype).ker : Set p.frame.degree.ker) ∧
    End.IsSemisimple (u p.frame.frob).val.val

theorem weil_realized_iff : WeilRealized fs ↔ FSWeilConditions fs := by
  constructor
  · intro hw R K X _ _ τ h
    obtain ⟨Z,hZ⟩ := hw R K X τ h
    rw [← hZ]
    exact ⟨Z.overAction,Z.inertiaFinite,Z.inertiaSmooth,Z.frobeniusSemisimple⟩
  intro hc R K X _ _ τ h
  obtain ⟨a,b,c,d⟩ := hc R K X τ h
  refine ⟨⟨fs R K X τ h,a,b,c,d,0,?_,⟨1,pow_one _⟩,?_⟩,rfl⟩
  · intro f _
    simp only [smul_zero,add_zero]
    exact hasDerivAt_const _ _
  · intro w
    rw [map_zero,smul_zero]

theorem fs_unique_from_center (fs' : LeviFSAt C p)
    (geom : LeviSeparation C p) (hr : ReadsFS fs T) (hr' : ReadsFS fs' T)
    (hw : FSWeilConditions fs) (hw' : FSWeilConditions fs')
    (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (h : SquareIntegrableModCenter τ) :
    ∃ g : K.frame.G, g.val ∈ K.frame.J ∧
      ∀ w, g * fs R K X τ h w * g⁻¹ = fs' R K X τ h w := by
  obtain ⟨Z,a⟩ := (weil_realized_iff fs).mpr hw R K X τ h
  obtain ⟨Z',b⟩ := (weil_realized_iff fs').mpr hw' R K X τ h
  rw [← a,← b]
  apply levi_weil_compare K Z geom Z'
  have : Nontrivial X := h.1.1.1
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  intro i _
  rw [a,b]
  apply smul_left_injective ℂ hx
  exact (hr R K X τ h i x).symm.trans (hr' R K X τ h i x)

#print axioms weil_realized_iff
#print axioms fs_unique_from_center
