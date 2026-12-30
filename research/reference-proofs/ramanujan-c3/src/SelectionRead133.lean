import SemisimpleRead133
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable (o : NormalizedOrders F) (Q : LocalWD p.frame (localDual B p))
    (geom : LeviSeparation C p) (hr : ReadsFS fs T) (hw : FSWeilConditions fs)

include geom hr hw in
theorem assignment_reads_iff {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (π : G.group.adelic →* End ℂ U) :
    FSAssignment fs o Q π ↔ V1Assignment T o Q π := by
  refine ⟨FSAssignment.read fs o Q T hr π,?_⟩
  rintro ⟨H,a,b,ρ,hρ,S,R,L,K,N,e,W,X,c,d,f,g,σ,τ,P,⟨hu,hp⟩,hs⟩
  exact ⟨H,a,b,ρ,hρ,S,R,L,K,N,e,W,X,c,d,f,g,σ,τ,P,hu,
    (square_iff_fs fs T K τ P geom hr ((weil_realized_iff fs).mpr hw)).mp hp,hs⟩

theorem square_choice_unique {R : StandardLevi (G.group.localPoints v) r}
    (K : DualLeviAt C p R) {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (P Z : LocalWD p.frame K.frame)
    (a : FSSquare fs K τ P) (b : FSSquare fs K τ Z) : Matches P Z := by
  obtain ⟨h,hp,g,hg,eg⟩ := a
  obtain ⟨_,hz,u,hu,eu⟩ := b
  apply Conjectures.GeneralizedRamanujan.PureCompletionUniqueness _ _ _ _ P Z hp hz
  refine ⟨u * g⁻¹,K.frame.J.mul_mem hu (K.frame.J.inv_mem hg),?_⟩
  intro w
  rw [← eg,← eu]
  group

#print axioms assignment_reads_iff
#print axioms square_choice_unique
