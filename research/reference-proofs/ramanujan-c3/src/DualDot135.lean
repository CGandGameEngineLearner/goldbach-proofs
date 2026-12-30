import PairedSum135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

def dotForm (D : BasedDual G B r) (x : Weight r) : Weight r →+ ℤ where
  toFun := rootDot D x
  map_zero' := by simp [rootDot,pairing]
  map_add' := by
    intro a b
    simp only [rootDot,map_add,pairing,Pi.add_apply,mul_add,Finset.sum_add_distrib]

def dualDot (D : BasedDual G B r) (x : Weight r) : Weight r :=
  fun i => dotForm D x (Pi.single i 1)

theorem dualDot_pairing (D : BasedDual G B r) (x y : Weight r) :
    pairing y (dualDot D x) = rootDot D x y := by
  have h : (∑ i, y i • (Pi.single i 1 : Weight r)) = y := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have e := congrArg (dotForm D x) h
  rw [map_sum] at e
  simp only [map_zsmul,smul_eq_mul] at e
  exact e

theorem sum_dot_pos (s : Finset (Weight r)) (hs : ∀ x ∈ s, x ∈ rootWeights D)
    (h : (∑ x ∈ s, x) ≠ 0) : 0 < rootDot D (∑ x ∈ s, x) (∑ x ∈ s, x) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply Finset.sum_pos'
  · exact fun f _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  refine ⟨rootSym.unit D,Finset.mem_univ _,?_⟩
  have he : (rootSym.unit D).lift (∑ x ∈ s, x) = ∑ x ∈ s, x := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x hx => (rootSym.unit D).eval ⟨x,hs x hx⟩
  rw [he]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

#print axioms dualDot_pairing
#print axioms sum_dot_pos
