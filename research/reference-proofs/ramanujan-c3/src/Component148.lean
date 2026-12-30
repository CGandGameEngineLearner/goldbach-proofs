import WordRoot148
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

def tagged (w : Weight r) (X : DoubleMat m) : Prop :=
  Word C w X ∨ Word C (-w) (rev X) ∨ (w = 0 ∧ X ∈ Set.range (axis C))

def component (w : Weight r) := Submodule.span ℂ {X | tagged C w X}

theorem zero_component : component C 0 ≤ axes C := by
  obtain ⟨H,hh⟩ := community_height D
  apply Submodule.span_le.mpr
  rintro X (a|b|⟨_,h⟩)
  · have k := word_height C hh a
    simp at k
  · have k := word_height C hh b
    simp at k
  · exact Submodule.subset_span h

theorem simple_component (i : SimpleIndex D) :
    component C i.val ≤ Submodule.span ℂ ({up C i,dn C i,axis C i} : Set (DoubleMat m)) := by
  obtain ⟨H,hh⟩ := community_height D
  have hp := hh _ i.property.1
  apply Submodule.span_le.mpr
  rintro X (a|b|⟨h,_⟩)
  · rw [word_simple C a i rfl]
    exact Submodule.subset_span (by simp)
  · have k := word_height C hh b
    rw [map_neg] at k
    omega
  · rw [h,map_zero] at hp
    omega

theorem component_rev {w X} (h : X ∈ component C w) : rev X ∈ component C (-w) := by
  unfold component at *
  induction h using Submodule.span_induction with
  | mem y k =>
    apply Submodule.subset_span
    rcases k with a|b|⟨rfl,i,rfl⟩
    · exact Or.inr (Or.inl (by rw [rev_rev,neg_neg];exact a))
    · exact Or.inl b
    · rw [rev_axis];exact Or.inr (Or.inr ⟨neg_zero, i,rfl⟩)
  | zero => rw [show rev (0 : DoubleMat m) = 0 by ext <;> simp [rev]];exact (component C _).zero_mem
  | add a b _ _ u v =>
    rw [show rev (a+b) = rev a + rev b by simp [rev]]
    exact (component C _).add_mem u v
  | smul c y _ k => rw [rev_smul];exact (component C _).smul_mem _ k

theorem base_positive {w X} (h : X ∈ component C w) (hn : X ≠ 0)
    (hs : w = 0 ∨ SimpleWeight D.target D.borel w ∨ SimpleWeight D.target D.borel (-w)) :
    0 < value X := by
  rcases hs with rfl|a|b
  · exact axes_positive C (zero_component C h) hn
  · exact rank_positive C ⟨w,a⟩ (simple_component C ⟨w,a⟩ h) hn
  · have k : rev X ≠ 0 := by
      intro e
      apply hn
      rw [← rev_rev X,e]
      ext <;> simp [rev]
    have hp := rank_positive C ⟨-w,b⟩ (simple_component C ⟨-w,b⟩ (component_rev C h)) k
    simpa [value,rev,Matrix.trace_mul_comm X.2ᴴ] using hp

#print axioms base_positive
