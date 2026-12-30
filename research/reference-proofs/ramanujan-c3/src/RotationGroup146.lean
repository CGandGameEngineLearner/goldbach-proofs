import Three146
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)



open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm


open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

def rankLift (i : SimpleIndex D) := (integrated C i).choose

theorem rank_upper (i : SimpleIndex D) (z : ℂ) :
    rankLift C i (elementary z) = C.pin i.val z := (integrated C i).choose_spec.1 z

theorem rank_lower (i : SimpleIndex D) (z : ℂ) :
    rankLift C i (dagger (elementary (star z))) = (lines C).v i z := by
  rw [dagger_elementary]
  exact (integrated C i).choose_spec.2 z

theorem rank_poly (i : SimpleIndex D) : polynomialRoots (rankLift C i) := by
  unfold polynomialRoots
  simp only [rank_upper,rank_lower]
  exact ⟨(pinned_positive (C := C) i).2.2.2.2.1,((lines C).root i).2.2.2.2.1⟩

def rotations : Set (GLPoints m ℂ) :=
  {g | ∃ (i : SimpleIndex D) (s : RankOne), s ∈ three ∧ rankLift C i s = g}

theorem finite_rotations : (rotations C).Finite := by
  have := finite_simple D
  have h : three.Finite := by
    change ({leftRot,rightRot,Integration.diagonal Reynolds.rotation} : Set RankOne).Finite
    simp
  refine (Set.finite_iUnion fun i => h.image (rankLift C i)).subset ?_
  rintro _ ⟨i,s,hs,rfl⟩
  exact Set.mem_iUnion.mpr ⟨i,s,hs,rfl⟩

def BoundedRotations : Prop := Uniform (Subgroup.closure (rotations C))

theorem velocity_from_rotations (h : BoundedRotations C) : SimpleVelocity C := by
  obtain ⟨H,hp,he⟩ := bounded_gram _ h
  apply (metric_iff_velocity C).mp
  refine ⟨H,hp,fun i => ?_⟩
  have ha := three_adj _ H (rank_poly C i)
    (fun s hs => he (Subgroup.subset_closure ⟨i,s,hs,rfl⟩))
  have e := rank_lower C i 1
  rw [star_one] at e
  unfold adjointAt at ha
  rw [rank_upper,e] at ha
  exact ha

#print axioms finite_rotations
#print axioms velocity_from_rotations

theorem rotations_iff_velocity : BoundedRotations C ↔ SimpleVelocity C := by
  refine ⟨velocity_from_rotations C,fun h => ?_⟩
  obtain ⟨H,hp,he⟩ := (metric_iff_velocity C).mpr h
  obtain ⟨P,hP⟩ := gram_basis hp
  have hi : Subgroup.closure (rotations C) ≤ isometries H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i,s,hs,rfl⟩
    have e := rank_lower C i 1
    rw [star_one] at e
    have ha : adjointAt (rankLift C i) H (elementary 1) := by
      unfold adjointAt
      rw [rank_upper,e]
      exact he i
    exact gram_invariant _ hp.isHermitian (adjoint_one _ (rank_poly C i) ha) s
      (Matrix.mem_unitaryGroup_iff'.mpr (three_ok s hs))
  exact conjugated_bound P _ (fun g hg => preserves_of_gram _ _ hP (hi hg))

#print axioms rotations_iff_velocity
