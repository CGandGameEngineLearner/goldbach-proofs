import Retract147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


variable {a : Weight r} {u : ℂ → GLPoints m ℂ}

def simpleVel (D : BasedDual G B r) : Set (Square m) :=
  {X | ∃ (b : Weight r) (x : ℂ → GLPoints m ℂ), SimpleWeight D.target D.borel b ∧
    (RootMap D.target (neutral B) b x ∨ RootMap D.target (neutral B) (-b) x) ∧ velocity x = X}

def rootAlgebra (D : BasedDual G B r) := Algebra.adjoin ℂ (simpleVel D)

theorem rootLie (h : RootMap D.target (neutral B) a u) :
    velocity u ∈ lieSpace (neutral B) :=
  root_velocity_lie (T := D.target) (Submodule.subset_span ⟨a,u,h,rfl⟩)

theorem root_closed (S : Subalgebra ℂ (Square m)) (h : RootMap D.target (neutral B) a u)
    (hs : velocity u ∈ S) (z : ℂ) : (u z).val ∈ S := by
  have he := nonzero_weight_root (T := D.target) (rootLie h)
    (velocity_nonzero h) _ h.1 (velocity_weight h)
  have e := line_unique h he 1 (by rw [exp_velocity,one_smul]) z
  rw [one_mul] at e
  rw [← e]
  exact exponential_closed S _ hs z

theorem root_in (hs : SimpleWeight D.target D.borel a)
    (h : RootMap D.target (neutral B) a u ∨ RootMap D.target (neutral B) (-a) u)
    (z : ℂ) : u z ∈ algebraGroup (rootAlgebra D) := by
  have hv : velocity u ∈ rootAlgebra D := Algebra.subset_adjoin ⟨a,u,hs,h,rfl⟩
  have aux {c : Weight r} (hu : RootMap D.target (neutral B) c u) :
      u z ∈ algebraGroup (rootAlgebra D) := by
    have hi : (u z)⁻¹ = u (-z) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← hu.2.2.1,add_neg_cancel,hu.2.1]
    exact ⟨root_closed _ hu hv _,by rw [hi]; exact root_closed _ hu hv _⟩
  exact h.elim aux aux

theorem torus_normal (D : BasedDual G B r) (t : SplitPoints r ℂ)
    (X : Square m) (h : X ∈ rootAlgebra D) : actMatrix (D.target.t t) X ∈ rootAlgebra D := by
  let g := D.target.t t
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    have hs : x ∈ rootAlgebra D := Algebra.subset_adjoin hx
    obtain ⟨b,v,_,hv,rfl⟩ := hx
    rcases hv with hv|hv <;> unfold actMatrix <;> rw [velocity_weight hv] <;>
      exact (rootAlgebra D).smul_mem hs _
  | algebraMap c =>
    unfold actMatrix
    rw [← Algebra.commutes,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
    exact (rootAlgebra D).algebraMap_mem _
  | add x y _ _ hx hy =>
    unfold actMatrix
    rw [Matrix.mul_add,Matrix.add_mul]
    exact (rootAlgebra D).add_mem hx hy
  | mul x y _ _ hx hy =>
    have e : actMatrix g (x*y) = actMatrix g x * actMatrix g y := by
      simp only [actMatrix,Matrix.mul_assoc,Units.inv_mul_cancel_left]
    rw [e]
    exact (rootAlgebra D).mul_mem hx hy

#print axioms torus_normal
#print axioms root_in
