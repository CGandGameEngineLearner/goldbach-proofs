import OrbitConsequence147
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

def pos (i : SimpleIndex D) := velocity (C.pin i.val)
def neg (i : SimpleIndex D) := velocity ((lines C).v i)
def br (X Y : Square m) := X*Y-Y*X
def cor (i : SimpleIndex D) := br (pos C i) (neg C i)

theorem stable : StableDirections B (lieSpace (neutral B)) :=
  fun g hg => normal_lie _ g (fun _ hx => (neutral B).mul_mem ((neutral B).mul_mem hg hx)
    ((neutral B).inv_mem hg))

theorem pos_lie (i : SimpleIndex D) : pos C i ∈ lieSpace (neutral B) :=
  rootLie (pinned_positive (C := C) i)

theorem neg_lie (i : SimpleIndex D) : neg C i ∈ lieSpace (neutral B) :=
  rootLie ((lines C).root i)

theorem cor_lie (i : SimpleIndex D) : cor C i ∈ lieSpace (neutral B) :=
  stable.commutator (pos_lie C i) (neg_lie C i)

theorem cor_fixed (i : SimpleIndex D) (t : SplitPoints r ℂ) :
    actMatrix (D.target.t t) (cor C i) = cor C i :=
  root_bracket_fixed (pinned_positive (C := C) i) ((lines C).root i) t

theorem cor_torus (i : SimpleIndex D) :
    ∃ t : ℂ → SplitPoints r ℂ, ∀ z, D.target.t (t z) = expMatrix (cor C i) z := by
  obtain ⟨t,ht,_⟩ := torus_lift D.target (cor_lie C i) (cor_fixed C i)
  exact ⟨t,ht⟩

theorem comm_cor (i : SimpleIndex D) (X : Square m)
    (hx : ∀ t, X * (D.target.t t).val = (D.target.t t).val * X) :
    X * cor C i = cor C i * X := by
  obtain ⟨t,ht⟩ := cor_torus C i
  have he (z : ℂ) : X * (expMatrix (cor C i) z).val = (expMatrix (cor C i) z).val * X := by
    rw [← ht,hx]
  have h := (expMatrix_deriv (cor C i)).const_mul X
  simp only [he] at h
  exact h.unique ((expMatrix_deriv _).mul_const X)

#print axioms comm_cor
