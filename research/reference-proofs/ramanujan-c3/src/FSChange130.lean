import FSConjugate130
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)
variable {C p} (f g : LeviFSAt C p) (o : NormalizedOrders F)
    {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (π : G.group.adelic →* End ℂ U)
    (P Q : LocalWD p.frame (localDual B p))

theorem reverse_parameter (h : Matches P Q) : Matches Q P := by
  obtain ⟨a,ha,he,hn⟩ := h
  refine ⟨a⁻¹,B.J.inv_mem ha,fun w => ?_,?_⟩
  · rw [← he]
    group
  rw [← hn]
  exact conjugate_cancel a.val _

theorem compose_parameter (Z : LocalWD p.frame (localDual B p))
    (h : Matches Z P) (e : Matches P Q) : Matches Z Q := by
  obtain ⟨a,ha,he,hn⟩ := h
  obtain ⟨b,hb,hh,hm⟩ := e
  refine ⟨b*a,B.J.mul_mem hb ha,fun w => ?_,?_⟩
  · rw [← hh,← he]
    group
  rw [← hm,← hn,Integration.conj_mul]
  rfl

theorem change_assignment (h : FSConjugate g f) (hm : Matches P Q)
    (hp : FSAssignment f o P π) : FSAssignment g o Q π := by
  obtain ⟨U',a,b,ρ,hρ,S,R,L,K,N,e,W,X,c,d,i,j,σ,τ,Z,hu,hs,hq,Y,hy,he⟩ := hp
  refine ⟨U',a,b,ρ,hρ,S,R,L,K,N,e,W,X,c,d,i,j,σ,τ,Z,hu,?_,hq,Y,hy,?_⟩
  · exact change_square g f h K τ Z hs
  exact compose_parameter P Q _ he hm

theorem assignment_iff (h : FSConjugate f g) (hm : Matches P Q) :
    FSAssignment f o P π ↔ FSAssignment g o Q π :=
  ⟨change_assignment f g o π P Q (FSConjugate.symm f g h) hm,
   change_assignment g f o π Q P h (reverse_parameter P Q hm)⟩

#print axioms assignment_iff
