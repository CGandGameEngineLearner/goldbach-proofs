import Triangle148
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

open AmbientModels
def graded (D : BasedDual G B r) (w : Weight r) (X : Square m) :=
  X ∈ lieSpace (neutral B) ∧ ∀ t, actMatrix (D.target.t t) X = (wtEval w t : ℂ) • X

def homogeneous (D : BasedDual G B r) (w : Weight r) (X : DoubleMat m) :=
  graded D w X.1 ∧ graded D (-w) X.2ᴴ

theorem graded.bracket {x y X Y} (hx : graded D x X) (hy : graded D y Y) :
    graded D (x+y) (br X Y) := by
  refine ⟨stable.commutator hx.1 hy.1,fun t => ?_⟩
  have e : wtEval (x+y) t = wtEval x t * wtEval y t := by
    simp [wtEval,_root_.zpow_add,Finset.prod_mul_distrib]
  change coordChange (D.target.t t) (X*Y-Y*X) = _
  rw [map_sub,map_mul,map_mul,e,Units.val_mul]
  change actMatrix (D.target.t t) X * actMatrix (D.target.t t) Y -
    actMatrix (D.target.t t) Y * actMatrix (D.target.t t) X = _
  rw [hx.2,hy.2,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
    smul_smul,smul_smul,mul_comm (wtEval y t : ℂ),← smul_sub]
  rfl

theorem homogeneous.comm_mem {x y X Y} (hx : homogeneous D x X) (hy : homogeneous D y Y) :
    homogeneous D (x+y) (comm X Y) := by
  refine ⟨hx.1.bracket hy.1,?_⟩
  rw [neg_add_rev]
  simpa [comm,br] using hy.2.bracket hx.2

theorem up_weight (i : SimpleIndex D) : homogeneous D i.val (up C i) := by
  refine ⟨⟨pos_lie C i,velocity_weight (pinned_positive (C := C) i)⟩,?_⟩
  change graded D _ (neg C i)ᴴᴴ
  rw [Matrix.conjTranspose_conjTranspose]
  exact ⟨neg_lie C i,velocity_weight ((lines C).root i)⟩

theorem word_weight {w X} (h : Word C w X) : homogeneous D w X := by
  induction h with
  | single i => exact up_weight C i
  | more i _ _ ih => exact (up_weight C i).comm_mem ih

#print axioms word_weight
