import Lower148
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


open scoped ComplexOrder
namespace CompactLie

def pieces : Set (DoubleMat m) :=
  {X | (∃ w, Word C w X) ∨ (∃ w, Word C w (rev X)) ∨ X ∈ Set.range (axis C)}

def tri := Submodule.span ℂ (pieces C)

theorem upper_tri : upper C ≤ tri C := by
  apply sup_le
  · exact Submodule.span_mono (fun _ h => Or.inl h)
  · exact Submodule.span_mono (fun _ h => Or.inr (Or.inr h))

theorem tri_rev {X} (h : X ∈ tri C) : rev X ∈ tri C := by
  unfold tri at *
  induction h using Submodule.span_induction with
  | mem y k =>
    apply Submodule.subset_span
    rcases k with a|b|⟨i,rfl⟩
    · exact Or.inr (Or.inl (by rw [rev_rev];exact a))
    · exact Or.inl b
    · rw [rev_axis];exact Or.inr (Or.inr ⟨i,rfl⟩)
  | zero => rw [show rev (0 : DoubleMat m) = 0 by ext <;> simp [rev]];exact (tri C).zero_mem
  | add a b _ _ u v =>
    rw [show rev (a+b) = rev a + rev b by simp [rev]]
    exact (tri C).add_mem u v
  | smul c y _ k => rw [rev_smul];exact (tri C).smul_mem _ k

theorem tri_up (i : SimpleIndex D) {X} (h : X ∈ tri C) :
    comm (up C i) X ∈ tri C := by
  refine comm_span ?_ h
  rintro Y (⟨w,k⟩|⟨w,k⟩|⟨j,rfl⟩)
  · exact upper_tri C (Submodule.mem_sup_left (raise_upper C i
      (Submodule.mem_sup_left (word_mem C k))))
  · have e := tri_rev C (upper_tri C (lower_word C i k))
    rw [rev_comm,rev_dn,rev_rev] at e
    exact (tri C).neg_mem_iff.mp e
  · exact upper_tri C (Submodule.mem_sup_left (raise_upper C i
      (Submodule.mem_sup_right (Submodule.subset_span ⟨j,rfl⟩))))

theorem tri_dn (i : SimpleIndex D) {X} (h : X ∈ tri C) :
    comm (dn C i) X ∈ tri C := by
  have e := tri_rev C (tri_up C i (tri_rev C h))
  rw [rev_comm,rev_up,rev_rev] at e
  exact (tri C).neg_mem_iff.mp e

#print axioms tri_up
#print axioms tri_dn
