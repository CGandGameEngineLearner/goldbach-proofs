import Words148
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

def upper := plus C ⊔ axes C

theorem raise_upper (i : SimpleIndex D) {X} (h : X ∈ upper C) :
    comm (up C i) X ∈ plus C := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  rw [show comm (up C i) (a+b) = comm (up C i) a + comm (up C i) b by unfold comm;noncomm_ring]
  apply (plus C).add_mem
  · refine comm_span ?_ ha
    rintro Y ⟨w,k⟩
    by_cases he : Y = 0
    · simp [he,comm]
    exact word_mem C (Word.more i k he)
  · refine comm_span ?_ hb
    rintro _ ⟨j,rfl⟩
    obtain ⟨d,_,he,_⟩ := comm_axis C j i
    rw [skew,he]
    exact (plus C).neg_mem ((plus C).smul_mem d (word_mem C (Word.single i)))

theorem lower_word (i : SimpleIndex D) {w X} (h : Word C w X) :
    comm (dn C i) X ∈ upper C := by
  induction h with
  | single j =>
    rw [skew]
    by_cases he : j = i
    · subst j
      rw [comm_up_dn]
      exact Submodule.mem_sup_right ((axes C).neg_mem (Submodule.subset_span ⟨i,rfl⟩))
    rw [comm_cross C _ _ he,neg_zero]
    exact (upper C).zero_mem
  | more j h _ ih =>
    rw [jac]
    apply Submodule.mem_sup_left
    apply (plus C).add_mem _ (raise_upper C j ih)
    rw [skew (dn C i)]
    by_cases he : j = i
    · subst j
      obtain ⟨d,hd⟩ := axis_word C i h
      rw [comm_up_dn,← neg_one_smul ℂ (axis C i),scale_comm,hd]
      exact (plus C).smul_mem _ ((plus C).smul_mem _ (word_mem C h))
    rw [comm_cross C _ _ he]
    simp [comm]

theorem lower_plus (i : SimpleIndex D) {X} (h : X ∈ plus C) :
    comm (dn C i) X ∈ upper C := by
  refine comm_span ?_ h
  rintro _ ⟨w,k⟩
  exact lower_word C i k

#print axioms raise_upper
#print axioms lower_plus
