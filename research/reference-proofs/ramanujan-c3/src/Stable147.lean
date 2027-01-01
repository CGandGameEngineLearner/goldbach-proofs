import SimpleAlg147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


def movesInto (S : Subalgebra ℂ (Square m)) (x : GLPoints m ℂ) : Prop :=
  ∀ Y ∈ S, actMatrix x Y ∈ S

theorem move_both {S : Subalgebra ℂ (Square m)} {x y : GLPoints m ℂ}
    (hx : movesInto S x) (hy : movesInto S y) : movesInto S (x*y) := by
  intro Z hz
  have e : actMatrix (x*y) Z = actMatrix x (actMatrix y Z) := by
    simp only [actMatrix,_root_.mul_inv_rev,Units.val_mul,Matrix.mul_assoc]
  rw [e]
  exact hx _ (hy _ hz)

theorem stable_root_algebra (D : BasedDual G B r) :
    StableDirections B (rootAlgebra D).toSubmodule := by
  intro x hx
  rw [← based_generation D] at hx
  suffices movesInto (rootAlgebra D) x ∧ movesInto (rootAlgebra D) x⁻¹ from this.1
  induction hx using Subgroup.closure_induction with
  | one => simp [movesInto,actMatrix]
  | mul x y _ _ hx hy => rw [_root_.mul_inv_rev];exact ⟨move_both hx.1 hy.1,move_both hy.2 hx.2⟩
  | inv x _ hx => rw [inv_inv];exact hx.symm
  | mem x hx =>
    rcases hx with ⟨t,rfl⟩|⟨a,u,z,ha,hu,rfl⟩
    · rw [← map_inv]
      exact ⟨torus_normal D t,torus_normal D _⟩
    have hm (g : GLPoints m ℂ) (hg : g ∈ algebraGroup (rootAlgebra D)) :
        movesInto (rootAlgebra D) g := fun X hX =>
      (rootAlgebra D).mul_mem ((rootAlgebra D).mul_mem hg.1 hX) hg.2
    exact ⟨hm _ (root_in ha hu z),hm _ ((algebraGroup _).inv_mem (root_in ha hu z))⟩

#print axioms stable_root_algebra

theorem mixed_algebra : mixed C ≤ algebraGroup (rootAlgebra D) := by
  rw [mixed,Subgroup.closure_le]
  rintro _ ⟨i,s,_,rfl⟩
  have h : ∀ z, rankLift C i (negative z) = (lines C).v i z :=
    (integrated C i).choose_spec.2
  exact pair_range (rankLift C i) (rank_upper C i) h _
    (root_in i.property (Or.inl (pinned_positive (C := C) i)))
    (root_in i.property (Or.inr ((lines C).root i))) ⟨s,rfl⟩

#print axioms mixed_algebra
