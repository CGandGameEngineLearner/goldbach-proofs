import CompactLimit136
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

theorem levi_compact_completion (P : LocalWD p.frame K.frame) (ha : CompactApproximation P) :
    ∃ Z : LocalWD p.frame K.frame, Z.r = P.r ∧ PureZero Z := by
  obtain ⟨Q,hq,he⟩ := compact_limit P ha
  obtain ⟨g,hg,e⟩ := levi_weil_compare K Q (levi_separation C p) P (fun b _ => congrFun he b)
  exact pure_representative P Q hq g hg e

def SquareCenterApprox : Prop :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (h : SquareIntegrableModCenter τ),
    ∃ P : LocalWD p.frame K.frame,
      LocalWordTest (T R K) { V := X, π := τ, smooth := h.1.2.1 } P ∧ CompactApproximation P

theorem supply_of_compact (h : SquareCenterApprox T) : SquareCenterSupply T := by
  intro S L X _ _ τ ht
  obtain ⟨P,hr,ha⟩ := h S L X τ ht
  obtain ⟨Z,hz,hp⟩ := levi_compact_completion L P ha
  refine ⟨Z,ht,hp,fun i x => ?_⟩
  rw [hz]
  exact hr i x

#print axioms levi_compact_completion
#print axioms supply_of_compact
