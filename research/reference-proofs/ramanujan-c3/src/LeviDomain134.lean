import LeviIrred134
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

open Reynolds
variable {C p} {S : StandardLevi (G.group.localPoints v) r}
    (K : DualLeviAt C p S)
open WeilRigidity MvPolynomial
theorem levi_nonzero (f : regularTuples K.frame.J 1) (hf : f ≠ 0) :
    ∃ p : Reg m ℂ, (∃ g ∈ K.frame.J.comap (asGL m).toMonoidHom, eval (entriesInv g) p ≠ 0) ∧
      ∀ g, ∀ h : g ∈ K.frame.J.comap (asGL m).toMonoidHom, eval (entriesInv g) p = f.val (fun _ => ⟨asGL m g,h⟩) := by
  obtain ⟨q,hq⟩ := f.property
  have e (g) (h : g ∈ K.frame.J.comap (asGL m).toMonoidHom) :
      eval (entriesInv g) (bind₁ neutralSlots q) = f.val (fun _ => ⟨asGL m g,h⟩) := by
    rw [neutral_poly,← hq];rfl
  refine ⟨_,?_,e⟩
  by_contra! hn
  apply hf
  apply Subtype.ext
  funext t
  have ht : t = fun _ => t 0 := funext fun i => congrArg t (Subsingleton.elim i 0)
  rw [ht]
  obtain ⟨z,hz⟩ := t 0
  obtain ⟨g,rfl⟩ := (asGL m).surjective z
  exact (e g hz).symm.trans (hn g hz)

theorem levi_domain : IsDomain (regularTuples K.frame.J 1) := by
  have : NoZeroDivisors (regularTuples K.frame.J 1) := by
    constructor
    intro f g he
    by_contra! hn
    obtain ⟨p,hp,ep⟩ := levi_nonzero K f hn.1
    obtain ⟨q,hq,eq⟩ := levi_nonzero K g hn.2
    obtain ⟨a,ha,h₁,h₂⟩ := levi_irreducible K p q hp hq
    rw [ep a ha] at h₁
    rw [eq a ha] at h₂
    exact mul_ne_zero h₁ h₂
      (congrArg (fun z : regularTuples K.frame.J 1 => z.val (fun _ => ⟨asGL m a,ha⟩)) he)
  exact NoZeroDivisors.to_isDomain _

#print axioms levi_domain
